--i386DX Emulator

local ffi = require("ffi")
local bit = bit32
local band, bor, bxor, bnot = bit.band, bit.bor, bit.bxor, bit.bnot
local lshift, rshift, arshift = bit.lshift, bit.rshift, bit.arshift

local FL_CF = 0x0001
local FL_PF = 0x0004
local FL_AF = 0x0010
local FL_ZF = 0x0040
local FL_SF = 0x0080
local FL_TF = 0x0100
local FL_IF = 0x0200
local FL_DF = 0x0400
local FL_OF = 0x0800

local function parity8(x)
    x = band(x, 0xFF)
    x = bxor(x, rshift(x, 4))
    x = bxor(x, rshift(x, 2))
    x = bxor(x, rshift(x, 1))
    return band(x, 1) == 0
end

local function add_flags(a, b, r, size)
    size = size or 32
    local mask = size == 8 and 0xFF or (size == 16 and 0xFFFF or 0xFFFFFFFF)
    local sign_bit = size == 8 and 0x80 or (size == 16 and 0x8000 or 0x80000000)

    a, b, r = band(a, mask), band(b, mask), band(r, mask)

    local cf = r < a
    local af = band(bxor(bxor(a, b), r), 0x10) ~= 0
    local of = band(band(bxor(a, r), bxor(b, r)), sign_bit) ~= 0
    local zf = r == 0
    local sf = band(r, sign_bit) ~= 0
    local pf = parity8(r)
    return cf, af, of, zf, sf, pf
end

local function sub_flags(a, b, r, size)
    size = size or 32
    local mask = size == 8 and 0xFF or (size == 16 and 0xFFFF or 0xFFFFFFFF)
    local sign_bit = size == 8 and 0x80 or (size == 16 and 0x8000 or 0x80000000)

    a, b, r = band(a, mask), band(b, mask), band(r, mask)

    local cf = a < b
    local af = band(bxor(bxor(a, b), r), 0x10) ~= 0
    local of = band(band(bxor(a, r), bxor(a, b)), sign_bit) ~= 0
    local zf = r == 0
    local sf = band(r, sign_bit) ~= 0
    local pf = parity8(r)
    return cf, af, of, zf, sf, pf
end

local function logic_flags(r, size)
    size = size or 32
    local mask = size == 8 and 0xFF or (size == 16 and 0xFFFF or 0xFFFFFFFF)
    local sign_bit = size == 8 and 0x80 or (size == 16 and 0x8000 or 0x80000000)

    r = band(r, mask)
    return false, false, false, r == 0, band(r, sign_bit) ~= 0, parity8(r)
end

local function shl_flags(val, count, result, size)
    size = size or 32
    local sign_bit = size == 8 and 0x80 or (size == 16 and 0x8000 or 0x80000000)

    if count == 0 then
        return nil
    end

    local cf = band(rshift(val, size - count), 1) ~= 0
    local of = (count == 1) and (band(result, sign_bit) ~= 0) ~= cf or false
    local zf = result == 0
    local sf = band(result, sign_bit) ~= 0
    local pf = parity8(result)
    return cf, false, of, zf, sf, pf
end

local function shr_flags(val, count, result, size)
    size = size or 32
    local sign_bit = size == 8 and 0x80 or (size == 16 and 0x8000 or 0x80000000)

    if count == 0 then
        return nil
    end

    local cf = band(rshift(val, count - 1), 1) ~= 0
    local of = (count == 1) and band(val, sign_bit) ~= 0 or false
    local zf = result == 0
    local sf = band(result, sign_bit) ~= 0
    local pf = parity8(result)
    return cf, false, of, zf, sf, pf
end

local block_cache = {}
local ret_cache = {}
local page_version = {}
local trace_enabled = false

local function mem_read8(mem, a)
    a = band(a, 0xFFFFFFFF)
    return mem[a] or 0
end

local function mem_read16(mem, a)
    local lo = mem_read8(mem, a)
    local hi = mem_read8(mem, a + 1)
    return bor(lo, lshift(hi, 8))
end

local function mem_read32(mem, a)
    local lo = mem_read16(mem, a)
    local hi = mem_read16(mem, a + 2)
    return bor(lo, lshift(hi, 16))
end

local function mem_write8(mem, a, v)
    a = band(a, 0xFFFFFFFF)
    mem[a] = band(v, 0xFF)
    local p = rshift(a, 12)
    page_version[p] = (page_version[p] or 0) + 1
    for addr, blk in pairs(block_cache) do
        if blk.ir.pages[p] then
            block_cache[addr] = nil
        end
    end
end

local function mem_write16(mem, a, v)
    mem_write8(mem, a, v)
    mem_write8(mem, a + 1, rshift(v, 8))
end

local function mem_write32(mem, a, v)
    mem_write16(mem, a, v)
    mem_write16(mem, a + 2, rshift(v, 16))
end

local function decode_sib(mem, ip)
    local sib = mem_read8(mem, ip)
    local scale = rshift(sib, 6)
    local index = band(rshift(sib, 3), 7)
    local base = band(sib, 7)
    return {scale = scale, index = index, base = base, len = 1}
end

local function decode_modrm(mem, ip, addr_size)
    addr_size = addr_size or 32
    local modrm = mem_read8(mem, ip)
    local mod = rshift(modrm, 6)
    local reg = band(rshift(modrm, 3), 7)
    local rm = band(modrm, 7)

    local len = 1
    local disp = 0
    local sib = nil

    if addr_size == 32 then
        if mod == 0 then
            if rm == 4 then
                sib = decode_sib(mem, ip + 1)
                len = len + sib.len
                if sib.base == 5 then
                    disp = mem_read32(mem, ip + len)
                    len = len + 4
                end
            elseif rm == 5 then
                disp = mem_read32(mem, ip + 1)
                len = 5
            end
        elseif mod == 1 then
            if rm == 4 then
                sib = decode_sib(mem, ip + 1)
                len = len + sib.len
            end
            disp = ffi.cast("int8_t", mem_read8(mem, ip + len))
            len = len + 1
        elseif mod == 2 then
            if rm == 4 then
                sib = decode_sib(mem, ip + 1)
                len = len + sib.len
            end
            disp = ffi.cast("int32_t", mem_read32(mem, ip + len))
            len = len + 4
        end
    end

    return {
        mod = mod,
        reg = reg,
        rm = rm,
        disp = disp,
        sib = sib,
        len = len,
        addr_size = addr_size
    }
end

local reg_names = {
    [8] = {"al", "cl", "dl", "bl", "ah", "ch", "dh", "bh"},
    [16] = {"ax", "cx", "dx", "bx", "sp", "bp", "si", "di"},
    [32] = {"eax", "ecx", "edx", "ebx", "esp", "ebp", "esi", "edi"}
}

local function get_rm_operand(modrm, size)
    size = size or 32
    local rnames = reg_names[size]

    if modrm.mod == 3 then
        return rnames[modrm.rm + 1], nil
    else
        local addr_parts = {}

        if modrm.sib then
            local sib = modrm.sib
            if sib.base == 5 and modrm.mod == 0 then
            else
                table.insert(addr_parts, reg_names[32][sib.base + 1])
            end

            if sib.index ~= 4 then
                local scale_val = lshift(1, sib.scale)
                if scale_val == 1 then
                    table.insert(addr_parts, reg_names[32][sib.index + 1])
                else
                    table.insert(addr_parts, reg_names[32][sib.index + 1] .. "*" .. scale_val)
                end
            end
        else
            if modrm.mod == 0 and modrm.rm == 5 then
            else
                table.insert(addr_parts, reg_names[32][modrm.rm + 1])
            end
        end

        if modrm.disp ~= 0 then
            if modrm.disp > 0 then
                table.insert(addr_parts, tostring(modrm.disp))
            else
                table.insert(addr_parts, "(" .. tostring(modrm.disp) .. ")")
            end
        elseif #addr_parts == 0 then
            table.insert(addr_parts, tostring(modrm.disp))
        end

        local addr_expr = table.concat(addr_parts, "+")

        local read_fn = size == 8 and "mem_read8" or (size == 16 and "mem_read16" or "mem_read32")
        local write_fn = size == 8 and "mem_write8" or (size == 16 and "mem_write16" or "mem_write32")

        return nil, {addr = addr_expr, read = read_fn, write = write_fn}
    end
end

local grp1_ops = {"add", "or", "adc", "sbb", "and", "sub", "xor", "cmp"}

local function decode(cpu, mem, ip)
    local start_ip = ip
    local op_size = 32
    local addr_size = 32
    local rep_prefix = nil
    local seg_override = nil

    while true do
        local prefix = mem_read8(mem, ip)

        if prefix == 0x66 then
            op_size = 16
            ip = ip + 1
        elseif prefix == 0x67 then
            addr_size = 16
            ip = ip + 1
        elseif prefix == 0xF3 then
            rep_prefix = "rep"
            ip = ip + 1
        elseif prefix == 0xF2 then
            rep_prefix = "repne"
            ip = ip + 1
        elseif prefix == 0x2E or prefix == 0x36 or prefix == 0x3E or prefix == 0x26 or prefix == 0x64 or prefix == 0x65 then
            seg_override = prefix
            ip = ip + 1
        else
            break
        end
    end

    local op = mem_read8(mem, ip)
    local len = ip - start_ip + 1

    if op >= 0x80 and op <= 0x83 then
        local modrm = decode_modrm(mem, ip + 1, addr_size)
        local alu_op = grp1_ops[modrm.reg + 1]
        local size = (op == 0x80 or op == 0x82) and 8 or op_size
        local imm_size = (op == 0x81) and op_size or 8
        local imm

        if imm_size == 8 then
            imm = ffi.cast("int8_t", mem_read8(mem, ip + 1 + modrm.len))
        elseif imm_size == 16 then
            imm = ffi.cast("int16_t", mem_read16(mem, ip + 1 + modrm.len))
        else
            imm = ffi.cast("int32_t", mem_read32(mem, ip + 1 + modrm.len))
        end

        return {
            kind = "alu_rm_imm",
            op = alu_op,
            modrm = modrm,
            imm = imm,
            size = size,
            len = len + modrm.len + (imm_size / 8)
        }
    end

    if op == 0xFF then
        local modrm = decode_modrm(mem, ip + 1, addr_size)

        if modrm.reg == 2 then
            return {
                kind = "call_rm",
                modrm = modrm,
                size = op_size,
                len = len + modrm.len
            }
        elseif modrm.reg == 4 then
            return {
                kind = "jmp_rm",
                modrm = modrm,
                size = op_size,
                len = len + modrm.len
            }
        elseif modrm.reg == 6 then
            return {
                kind = "push_rm",
                modrm = modrm,
                size = op_size,
                len = len + modrm.len
            }
        end
    end

    if op == 0xF6 or op == 0xF7 then
        local modrm = decode_modrm(mem, ip + 1, addr_size)
        local size = op == 0xF6 and 8 or op_size
        local operations = {"test", "test", "not", "neg", "mul", "imul", "div", "idiv"}
        local grp_op = operations[modrm.reg + 1]

        local extra_len = 0
        local imm = nil
        if modrm.reg == 0 or modrm.reg == 1 then
            if size == 8 then
                imm = mem_read8(mem, ip + 1 + modrm.len)
                extra_len = 1
            elseif size == 16 then
                imm = mem_read16(mem, ip + 1 + modrm.len)
                extra_len = 2
            else
                imm = mem_read32(mem, ip + 1 + modrm.len)
                extra_len = 4
            end
        end

        return {
            kind = "grp3",
            op = grp_op,
            modrm = modrm,
            imm = imm,
            size = size,
            len = len + modrm.len + extra_len
        }
    end

    if (op >= 0xC0 and op <= 0xC1) or (op >= 0xD0 and op <= 0xD3) then
        local modrm = decode_modrm(mem, ip + 1, addr_size)
        local size = (op == 0xC0 or op == 0xD0 or op == 0xD2) and 8 or op_size
        local shift_ops = {"rol", "ror", "rcl", "rcr", "shl", "shr", "sal", "sar"}
        local shift_op = shift_ops[modrm.reg + 1]

        local count
        local extra_len = 0
        if op == 0xC0 or op == 0xC1 then
            count = mem_read8(mem, ip + 1 + modrm.len)
            extra_len = 1
        elseif op == 0xD0 or op == 0xD1 then
            count = 1
        else
            count = "cl"
        end

        return {
            kind = "shift",
            op = shift_op,
            modrm = modrm,
            count = count,
            size = size,
            len = len + modrm.len + extra_len
        }
    end

    if op == 0x8D then
        local modrm = decode_modrm(mem, ip + 1, addr_size)
        return {
            kind = "lea",
            modrm = modrm,
            len = len + modrm.len
        }
    end

    if op == 0x86 or op == 0x87 then
        local modrm = decode_modrm(mem, ip + 1, addr_size)
        local size = op == 0x86 and 8 or op_size
        return {
            kind = "xchg",
            modrm = modrm,
            size = size,
            len = len + modrm.len
        }
    end

    if op >= 0x90 and op <= 0x97 then
        if op == 0x90 then
            return {kind = "nop", len = len}
        end
        return {
            kind = "xchg_eax",
            reg = op - 0x90,
            size = op_size,
            len = len
        }
    end

    if op == 0x0F then
        local op2 = mem_read8(mem, ip + 1)
        len = len + 1
    
        if op2 >= 0x90 and op2 <= 0x9F then
            local modrm = decode_modrm(mem, ip + 2, addr_size)
            return {
                kind = "setcc",
                cond = op2 - 0x90,
                modrm = modrm,
                len = len + modrm.len
            }
        end

        if op2 == 0xB6 or op2 == 0xB7 then
            local modrm = decode_modrm(mem, ip + 2, addr_size)
            local src_size = op2 == 0xB6 and 8 or 16
            return {
                kind = "movzx",
                modrm = modrm,
                src_size = src_size,
                dst_size = op_size,
                len = len + modrm.len
            }
        end

        if op2 == 0xBE or op2 == 0xBF then
            local modrm = decode_modrm(mem, ip + 2, addr_size)
            local src_size = op2 == 0xBE and 8 or 16
            return {
                kind = "movsx",
                modrm = modrm,
                src_size = src_size,
                dst_size = op_size,
                len = len + modrm.len
            }
        end

        if op2 >= 0x80 and op2 <= 0x8F then
            return {
                kind = "jcc",
                cond = op2 - 0x80,
                rel = ffi.cast("int32_t", mem_read32(mem, ip + 2)),
                len = len + 4
            }
        end

        if op2 >= 0x40 and op2 <= 0x4F then
            local modrm = decode_modrm(mem, ip + 2, addr_size)
            return {
                kind = "cmovcc",
                cond = op2 - 0x40,
                modrm = modrm,
                size = op_size,
                len = len + modrm.len
            }
        end
    end

    if op == 0x69 or op == 0x6B then
        local modrm = decode_modrm(mem, ip + 1, addr_size)
        local imm_size = op == 0x69 and op_size or 8
        local imm
        if imm_size == 8 then
            imm = ffi.cast("int8_t", mem_read8(mem, ip + 1 + modrm.len))
        elseif imm_size == 16 then
            imm = ffi.cast("int16_t", mem_read16(mem, ip + 1 + modrm.len))
        else
            imm = ffi.cast("int32_t", mem_read32(mem, ip + 1 + modrm.len))
        end

        return {
            kind = "imul_rmi",
            modrm = modrm,
            imm = imm,
            size = op_size,
            len = len + modrm.len + (imm_size / 8)
        }
    end

    if op == 0x0F and mem_read8(mem, ip + 1) == 0xAF then
        local modrm = decode_modrm(mem, ip + 2, addr_size)
        return {
            kind = "imul_rm",
            modrm = modrm,
            size = op_size,
            len = len + 1 + modrm.len
        }
    end

    if op >= 0xE0 and op <= 0xE2 then
        return {
            kind = "loop",
            variant = op - 0xE0,
            rel = ffi.cast("int8_t", mem_read8(mem, ip + 1)),
            len = len + 1
        }
    end

    if op == 0xA6 or op == 0xA7 then
        local size = op == 0xA6 and 8 or op_size
        return {
            kind = "string_op",
            op = op == 0xA6 and "cmpsb" or "cmps",
            size = size,
            len = len
        }
    end

    if rep_prefix and ((op >= 0xA4 and op <= 0xA7) or (op >= 0xAA and op <= 0xAF)) then
        local str_ops = {
            [0xA4] = {op = "movsb", size = 8},
            [0xA5] = {op = "movs", size = op_size},
            [0xA6] = {op = "cmpsb", size = 8},
            [0xA7] = {op = "cmps", size = op_size},
            [0xAA] = {op = "stosb", size = 8},
            [0xAB] = {op = "stos", size = op_size},
            [0xAC] = {op = "lodsb", size = 8},
            [0xAD] = {op = "lods", size = op_size},
            [0xAE] = {op = "scasb", size = 8},
            [0xAF] = {op = "scas", size = op_size}
        }
        local info = str_ops[op]
        return {
            kind = "rep_string",
            op = info.op,
            prefix = rep_prefix,
            size = info.size,
            len = len
        }
    end

    if op >= 0xA4 and op <= 0xAF then
        local str_ops = {
            [0xA4] = {op = "movsb", size = 8},
            [0xA5] = {op = "movs", size = op_size},
            [0xAA] = {op = "stosb", size = 8},
            [0xAB] = {op = "stos", size = op_size},
            [0xAC] = {op = "lodsb", size = 8},
            [0xAD] = {op = "lods", size = op_size},
            [0xAE] = {op = "scasb", size = 8},
            [0xAF] = {op = "scas", size = op_size}
        }
        local info = str_ops[op]
        if info then
            return {
                kind = "string_op",
                op = info.op,
                size = info.size,
                len = len
            }
        end
    end

    if op >= 0xB0 and op <= 0xBF then
        local reg_idx = band(op, 7)
        local size = op >= 0xB8 and op_size or 8
        local imm
        if size == 8 then
            imm = mem_read8(mem, ip + 1)
        elseif size == 16 then
            imm = mem_read16(mem, ip + 1)
        else
            imm = mem_read32(mem, ip + 1)
        end
        return {
            kind = "mov_ri",
            reg = reg_idx,
            imm = imm,
            size = size,
            len = len + (size / 8)
        }
    end

    if op == 0x88 or op == 0x89 then
        local modrm = decode_modrm(mem, ip + 1, addr_size)
        local size = op == 0x88 and 8 or op_size
        return {
            kind = "mov_mr",
            modrm = modrm,
            size = size,
            len = len + modrm.len
        }
    end

    if op == 0x8A or op == 0x8B then
        local modrm = decode_modrm(mem, ip + 1, addr_size)
        local size = op == 0x8A and 8 or op_size
        return {
            kind = "mov_rm",
            modrm = modrm,
            size = size,
            len = len + modrm.len
        }
    end

    if op == 0xC6 or op == 0xC7 then
        local modrm = decode_modrm(mem, ip + 1, addr_size)
        local size = op == 0xC6 and 8 or op_size
        local imm
        if size == 8 then
            imm = mem_read8(mem, ip + 1 + modrm.len)
        elseif size == 16 then
            imm = mem_read16(mem, ip + 1 + modrm.len)
        else
            imm = mem_read32(mem, ip + 1 + modrm.len)
        end
        return {
            kind = "mov_mi",
            modrm = modrm,
            imm = imm,
            size = size,
            len = len + modrm.len + (size / 8)
        }
    end

    local alu_table = {
        [0x00] = {"add", 8},
        [0x01] = {"add", nil},
        [0x02] = {"add", 8},
        [0x03] = {"add", nil},
        [0x08] = {"or", 8},
        [0x09] = {"or", nil},
        [0x0A] = {"or", 8},
        [0x0B] = {"or", nil},
        [0x10] = {"adc", 8},
        [0x11] = {"adc", nil},
        [0x12] = {"adc", 8},
        [0x13] = {"adc", nil},
        [0x18] = {"sbb", 8},
        [0x19] = {"sbb", nil},
        [0x1A] = {"sbb", 8},
        [0x1B] = {"sbb", nil},
        [0x20] = {"and", 8},
        [0x21] = {"and", nil},
        [0x22] = {"and", 8},
        [0x23] = {"and", nil},
        [0x28] = {"sub", 8},
        [0x29] = {"sub", nil},
        [0x2A] = {"sub", 8},
        [0x2B] = {"sub", nil},
        [0x30] = {"xor", 8},
        [0x31] = {"xor", nil},
        [0x32] = {"xor", 8},
        [0x33] = {"xor", nil},
        [0x38] = {"cmp", 8},
        [0x39] = {"cmp", nil},
        [0x3A] = {"cmp", 8},
        [0x3B] = {"cmp", nil}
    }

    if alu_table[op] then
        local modrm = decode_modrm(mem, ip + 1, addr_size)
        local info = alu_table[op]
        local size = info[2] or op_size
        local is_mr = band(op, 2) == 0
        return {
            kind = is_mr and "alu_mr" or "alu_rm",
            op = info[1],
            modrm = modrm,
            size = size,
            len = len + modrm.len
        }
    end

    local alu_eax = {
        [0x04] = {"add", 8},
        [0x05] = {"add", nil},
        [0x0C] = {"or", 8},
        [0x0D] = {"or", nil},
        [0x14] = {"adc", 8},
        [0x15] = {"adc", nil},
        [0x1C] = {"sbb", 8},
        [0x1D] = {"sbb", nil},
        [0x24] = {"and", 8},
        [0x25] = {"and", nil},
        [0x2C] = {"sub", 8},
        [0x2D] = {"sub", nil},
        [0x34] = {"xor", 8},
        [0x35] = {"xor", nil},
        [0x3C] = {"cmp", 8},
        [0x3D] = {"cmp", nil},
        [0xA8] = {"test", 8},
        [0xA9] = {"test", nil}
    }

    if alu_eax[op] then
        local info = alu_eax[op]
        local size = info[2] or op_size
        local imm
        if size == 8 then
            imm = mem_read8(mem, ip + 1)
        elseif size == 16 then
            imm = mem_read16(mem, ip + 1)
        else
            imm = mem_read32(mem, ip + 1)
        end
        return {
            kind = "alu_acc_imm",
            op = info[1],
            imm = imm,
            size = size,
            len = len + (size / 8)
        }
    end

    if op >= 0x40 and op <= 0x4F then
        return {
            kind = op >= 0x48 and "dec_r" or "inc_r",
            reg = band(op, 7),
            size = op_size,
            len = len
        }
    end

    if op >= 0x50 and op <= 0x57 then
        return {
            kind = "push_r",
            reg = op - 0x50,
            size = op_size,
            len = len
        }
    end

    if op >= 0x58 and op <= 0x5F then
        return {
            kind = "pop_r",
            reg = op - 0x58,
            size = op_size,
            len = len
        }
    end

    if op == 0x68 or op == 0x6A then
        local size = op == 0x68 and op_size or 8
        local imm
        if size == 8 then
            imm = ffi.cast("int8_t", mem_read8(mem, ip + 1))
        elseif size == 16 then
            imm = ffi.cast("int16_t", mem_read16(mem, ip + 1))
        else
            imm = ffi.cast("int32_t", mem_read32(mem, ip + 1))
        end
        return {
            kind = "push_imm",
            imm = imm,
            size = op_size,
            len = len + (size / 8)
        }
    end

    if op >= 0x70 and op <= 0x7F then
        return {
            kind = "jcc",
            cond = op - 0x70,
            rel = ffi.cast("int8_t", mem_read8(mem, ip + 1)),
            len = len + 1
        }
    end

    if op == 0xEB then
        return {
            kind = "jmp",
            rel = ffi.cast("int8_t", mem_read8(mem, ip + 1)),
            len = len + 1
        }
    end

    if op == 0xE9 then
        local rel = ffi.cast("int32_t", mem_read32(mem, ip + 1))
        return {
            kind = "jmp",
            rel = rel,
            len = len + 4
        }
    end

    if op == 0xE8 then
        local rel = ffi.cast("int32_t", mem_read32(mem, ip + 1))
        return {
            kind = "call",
            rel = rel,
            len = len + 4
        }
    end

    if op == 0xC3 then
        return {kind = "ret", len = len}
    end

    if op == 0xC2 then
        return {
            kind = "ret_imm",
            imm = mem_read16(mem, ip + 1),
            len = len + 2
        }
    end

    if op == 0xCD then
        return {
            kind = "int",
            num = mem_read8(mem, ip + 1),
            len = len + 1
        }
    end

    return {kind = "trap", op = op, len = len}
end

local function serialize_flags(emit)
    emit("  if flags_valid then")
    emit("    local f = band(cpu.eflags, bnot(0x8D5))")
    emit("    if cf then f = bor(f, FL_CF) end")
    emit("    if pf then f = bor(f, FL_PF) end")
    emit("    if af then f = bor(f, FL_AF) end")
    emit("    if zf then f = bor(f, FL_ZF) end")
    emit("    if sf then f = bor(f, FL_SF) end")
    emit("    if of then f = bor(f, FL_OF) end")
    emit("    cpu.eflags = f")
    emit("  end")
end

local function gen_cond_check(cond)
    local checks = {
        [0] = "of",
        [1] = "not of",
        [2] = "cf",
        [3] = "not cf",
        [4] = "zf",
        [5] = "not zf",
        [6] = "cf or zf",
        [7] = "not cf and not zf",
        [8] = "sf",
        [9] = "not sf",
        [10] = "pf",
        [11] = "not pf",
        [12] = "sf ~= of",
        [13] = "sf == of",
        [14] = "zf or (sf ~= of)",
        [15] = "not zf and (sf == of)"
    }
    return checks[cond]
end

local function get_reg_name(idx, size)
    return reg_names[size][idx + 1]
end

local function gen_alu_op(emit, op, dst, src, size, result_var)
    result_var = result_var or "r"
    local mask = size == 8 and "0xFF" or (size == 16 and "0xFFFF" or "0xFFFFFFFF")

    if op == "add" then
        emit("  local " .. result_var .. " = band(" .. dst .. " + " .. src .. ", " .. mask .. ")")
        emit("  cf,af,of,zf,sf,pf = add_flags(" .. dst .. ", " .. src .. ", " .. result_var .. ", " .. size .. ")")
    elseif op == "adc" then
        emit("  local carry = cf and 1 or 0")
        emit("  local " .. result_var .. " = band(" .. dst .. " + " .. src .. " + carry, " .. mask .. ")")
        emit(
            "  cf,af,of,zf,sf,pf = add_flags(" ..
                dst .. ", " .. src .. " + carry, " .. result_var .. ", " .. size .. ")"
        )
    elseif op == "sub" or op == "cmp" then
        emit("  local " .. result_var .. " = band(" .. dst .. " - " .. src .. ", " .. mask .. ")")
        emit("  cf,af,of,zf,sf,pf = sub_flags(" .. dst .. ", " .. src .. ", " .. result_var .. ", " .. size .. ")")
    elseif op == "sbb" then
        emit("  local borrow = cf and 1 or 0")
        emit("  local " .. result_var .. " = band(" .. dst .. " - " .. src .. " - borrow, " .. mask .. ")")
        emit(
            "  cf,af,of,zf,sf,pf = sub_flags(" ..
                dst .. ", " .. src .. " + borrow, " .. result_var .. ", " .. size .. ")"
        )
    elseif op == "and" or op == "test" then
        emit("  local " .. result_var .. " = band(" .. dst .. ", " .. src .. ")")
        emit("  cf,af,of,zf,sf,pf = logic_flags(" .. result_var .. ", " .. size .. ")")
    elseif op == "or" then
        emit("  local " .. result_var .. " = bor(" .. dst .. ", " .. src .. ")")
        emit("  cf,af,of,zf,sf,pf = logic_flags(" .. result_var .. ", " .. size .. ")")
    elseif op == "xor" then
        emit("  local " .. result_var .. " = bxor(" .. dst .. ", " .. src .. ")")
        emit("  cf,af,of,zf,sf,pf = logic_flags(" .. result_var .. ", " .. size .. ")")
    end

    emit("  flags_valid = true")
    return result_var
end

local function compile_block(cpu, mem)
    local start = bor(lshift(cpu.cs, 16), cpu.eip)
    local cached = block_cache[start]
    if cached then
        return cached
    end

    local ir = {pages = {}, exit = nil}
    local src = {}
    local emit = function(s)
        src[#src + 1] = s
    end

    emit("return function(cpu,mem,blk,ret_cache)")
    emit(" local band,bor,bxor,bnot = band,bor,bxor,bnot")
    emit(" local lshift,rshift,arshift = lshift,rshift,arshift")
    emit(" local add_flags,sub_flags,logic_flags = add_flags,sub_flags,logic_flags")
    emit(" local shl_flags,shr_flags = shl_flags,shr_flags")
    emit(" local mem_read8,mem_read16,mem_read32 = mem_read8,mem_read16,mem_read32")
    emit(" local mem_write8,mem_write16,mem_write32 = mem_write8,mem_write16,mem_write32")
    emit(" local FL_CF,FL_PF,FL_AF,FL_ZF,FL_SF,FL_OF,FL_DF = FL_CF,FL_PF,FL_AF,FL_ZF,FL_SF,FL_OF,FL_DF")
    emit(" return function(slice_end)")
    emit("  local eax,ecx,edx,ebx = cpu.eax,cpu.ecx,cpu.edx,cpu.ebx")
    emit("  local esp,ebp,esi,edi = cpu.esp,cpu.ebp,cpu.esi,cpu.edi")
    emit("  local ax,cx,dx,bx = band(eax,0xFFFF),band(ecx,0xFFFF),band(edx,0xFFFF),band(ebx,0xFFFF)")
    emit("  local sp,bp,si,di = band(esp,0xFFFF),band(ebp,0xFFFF),band(esi,0xFFFF),band(edi,0xFFFF)")
    emit("  local al,cl,dl,bl = band(eax,0xFF),band(ecx,0xFF),band(edx,0xFF),band(ebx,0xFF)")
    emit(
        "  local ah,ch,dh,bh = band(rshift(eax,8),0xFF),band(rshift(ecx,8),0xFF),band(rshift(edx,8),0xFF),band(rshift(ebx,8),0xFF)"
    )
    emit("  local eip = cpu.eip")
    emit("  local cycles = cpu.cycles")
    emit("  local flags_valid = false")
    emit("  local cf,pf,af,zf,sf,of = false,false,false,false,false,false")

    local pc = start
    local ins_count = 0
    local max_instructions = 100

    while ins_count < max_instructions do
        local ins = decode(cpu, mem, pc)
        ir.pages[rshift(pc, 12)] = page_version[rshift(pc, 12)] or 0

        if ins.kind == "nop" then
            emit("  eip = eip + " .. ins.len)
        elseif ins.kind == "mov_ri" then
            local reg = get_reg_name(ins.reg, ins.size)
            emit("  " .. reg .. " = " .. ins.imm)
            if ins.size == 32 then
                emit("  " .. get_reg_name(ins.reg, 16) .. " = band(" .. reg .. ", 0xFFFF)")
                emit("  " .. get_reg_name(ins.reg, 8) .. " = band(" .. reg .. ", 0xFF)")
            elseif ins.size == 16 then
                local reg32 = get_reg_name(ins.reg, 32)
                emit("  " .. reg32 .. " = bor(band(" .. reg32 .. ", 0xFFFF0000), " .. reg .. ")")
                emit("  " .. get_reg_name(ins.reg, 8) .. " = band(" .. reg .. ", 0xFF)")
            end
            emit("  eip = eip + " .. ins.len)
        elseif ins.kind == "mov_mr" or ins.kind == "mov_rm" then
            local reg_name = get_reg_name(ins.modrm.reg, ins.size)
            local reg_op, mem_op = get_rm_operand(ins.modrm, ins.size)

            if ins.kind == "mov_mr" then
                if reg_op then
                    emit("  " .. reg_op .. " = " .. reg_name)
                else
                    emit("  " .. mem_op.write .. "(mem, " .. mem_op.addr .. ", " .. reg_name .. ")")
                end
            else
                if reg_op then
                    emit("  " .. reg_name .. " = " .. reg_op)
                else
                    emit("  " .. reg_name .. " = " .. mem_op.read .. "(mem, " .. mem_op.addr .. ")")
                end
            end
            emit("  eip = eip + " .. ins.len)
        elseif ins.kind == "mov_mi" then
            local reg_op, mem_op = get_rm_operand(ins.modrm, ins.size)
            if reg_op then
                emit("  " .. reg_op .. " = " .. ins.imm)
            else
                emit("  " .. mem_op.write .. "(mem, " .. mem_op.addr .. ", " .. ins.imm .. ")")
            end
            emit("  eip = eip + " .. ins.len)
        elseif ins.kind == "lea" then
            local reg_name = get_reg_name(ins.modrm.reg, 32)
            local _, mem_op = get_rm_operand(ins.modrm, 32)
            if mem_op then
                emit("  " .. reg_name .. " = " .. mem_op.addr)
            end
            emit("  eip = eip + " .. ins.len)
        elseif ins.kind == "xchg" then
            local reg_name = get_reg_name(ins.modrm.reg, ins.size)
            local reg_op, mem_op = get_rm_operand(ins.modrm, ins.size)

            if reg_op then
                emit("  local tmp = " .. reg_name)
                emit("  " .. reg_name .. " = " .. reg_op)
                emit("  " .. reg_op .. " = tmp")
            else
                emit("  local tmp = " .. mem_op.read .. "(mem, " .. mem_op.addr .. ")")
                emit("  " .. mem_op.write .. "(mem, " .. mem_op.addr .. ", " .. reg_name .. ")")
                emit("  " .. reg_name .. " = tmp")
            end
            emit("  eip = eip + " .. ins.len)
        elseif ins.kind == "xchg_eax" then
            local reg = get_reg_name(ins.reg, ins.size)
            local acc = get_reg_name(0, ins.size)
            emit("  local tmp = " .. acc)
            emit("  " .. acc .. " = " .. reg)
            emit("  " .. reg .. " = tmp")
            emit("  eip = eip + " .. ins.len)
        elseif ins.kind == "movzx" then
            local reg_name = get_reg_name(ins.modrm.reg, ins.dst_size)
            local reg_op, mem_op = get_rm_operand(ins.modrm, ins.src_size)

            if reg_op then
                emit("  " .. reg_name .. " = " .. reg_op)
            else
                emit("  " .. reg_name .. " = " .. mem_op.read .. "(mem, " .. mem_op.addr .. ")")
            end
            emit("  eip = eip + " .. ins.len)
        elseif ins.kind == "movsx" then
            local reg_name = get_reg_name(ins.modrm.reg, ins.dst_size)
            local reg_op, mem_op = get_rm_operand(ins.modrm, ins.src_size)
            local sign_bit = ins.src_size == 8 and "0x80" or "0x8000"
            local extend = ins.src_size == 8 and "0xFFFFFF00" or "0xFFFF0000"

            if reg_op then
                emit(
                    "  " ..
                        reg_name ..
                            " = band(" ..
                                reg_op ..
                                    ", " ..
                                        sign_bit .. ") ~= 0 and bor(" .. reg_op .. ", " .. extend .. ") or " .. reg_op
                )
            else
                emit("  local val = " .. mem_op.read .. "(mem, " .. mem_op.addr .. ")")
                emit("  " .. reg_name .. " = band(val, " .. sign_bit .. ") ~= 0 and bor(val, " .. extend .. ") or val")
            end
            emit("  eip = eip + " .. ins.len)
        elseif ins.kind == "alu_acc_imm" or ins.kind == "alu_rm_imm" or ins.kind == "alu_mr" or ins.kind == "alu_rm" then
            local dst_str, src_str, dst_is_mem, addr_expr

            if ins.kind == "alu_acc_imm" then
                dst_str = get_reg_name(0, ins.size)
                src_str = tostring(ins.imm)
            elseif ins.kind == "alu_rm_imm" then
                local reg_op, mem_op = get_rm_operand(ins.modrm, ins.size)
                if reg_op then
                    dst_str = reg_op
                else
                    dst_is_mem = true
                    addr_expr = mem_op.addr
                    emit("  local addr = " .. addr_expr)
                    emit("  local dst_val = " .. mem_op.read .. "(mem, addr)")
                    dst_str = "dst_val"
                end
                src_str = tostring(ins.imm)
            elseif ins.kind == "alu_mr" then
                local reg_name = get_reg_name(ins.modrm.reg, ins.size)
                local reg_op, mem_op = get_rm_operand(ins.modrm, ins.size)
                if reg_op then
                    dst_str = reg_op
                else
                    dst_is_mem = true
                    addr_expr = mem_op.addr
                    emit("  local addr = " .. addr_expr)
                    emit("  local dst_val = " .. mem_op.read .. "(mem, addr)")
                    dst_str = "dst_val"
                end
                src_str = reg_name
            else
                local reg_name = get_reg_name(ins.modrm.reg, ins.size)
                local reg_op, mem_op = get_rm_operand(ins.modrm, ins.size)
                dst_str = reg_name
                if reg_op then
                    src_str = reg_op
                else
                    emit("  local src_val = " .. mem_op.read .. "(mem, " .. mem_op.addr .. ")")
                    src_str = "src_val"
                end
            end

            gen_alu_op(emit, ins.op, dst_str, src_str, ins.size, "r")

            if ins.op ~= "cmp" and ins.op ~= "test" then
                if dst_is_mem then
                    local write_fn =
                        ins.size == 8 and "mem_write8" or (ins.size == 16 and "mem_write16" or "mem_write32")
                    emit("  " .. write_fn .. "(mem, addr, r)")
                else
                    emit("  " .. dst_str .. " = r")
                end
            end

            emit("  eip = eip + " .. ins.len)
        elseif ins.kind == "inc_r" or ins.kind == "dec_r" then
            local reg = get_reg_name(ins.reg, ins.size)
            local op = ins.kind == "inc_r" and "+" or "-"
            local mask = ins.size == 8 and "0xFF" or (ins.size == 16 and "0xFFFF" or "0xFFFFFFFF")

            emit("  local old_cf = cf")
            emit("  local r = band(" .. reg .. " " .. op .. " 1, " .. mask .. ")")
            if ins.kind == "inc_r" then
                emit("  local dummy_cf")
                emit("  dummy_cf,af,of,zf,sf,pf = add_flags(" .. reg .. ", 1, r, " .. ins.size .. ")")
            else
                emit("  local dummy_cf")
                emit("  dummy_cf,af,of,zf,sf,pf = sub_flags(" .. reg .. ", 1, r, " .. ins.size .. ")")
            end
            emit("  cf = old_cf")
            emit("  " .. reg .. " = r")
            emit("  flags_valid = true")
            emit("  eip = eip + " .. ins.len)
        elseif ins.kind == "grp3" then
            local reg_op, mem_op = get_rm_operand(ins.modrm, ins.size)
            local val_str

            if reg_op then
                val_str = reg_op
            else
                emit("  local addr = " .. mem_op.addr)
                emit("  local val = " .. mem_op.read .. "(mem, addr)")
                val_str = "val"
            end

            if ins.op == "not" then
                local mask = ins.size == 8 and "0xFF" or (ins.size == 16 and "0xFFFF" or "0xFFFFFFFF")
                emit("  local r = band(bnot(" .. val_str .. "), " .. mask .. ")")
                if reg_op then
                    emit("  " .. reg_op .. " = r")
                else
                    emit("  " .. mem_op.write .. "(mem, addr, r)")
                end
            elseif ins.op == "neg" then
                local mask = ins.size == 8 and "0xFF" or (ins.size == 16 and "0xFFFF" or "0xFFFFFFFF")
                emit("  local r = band(-" .. val_str .. ", " .. mask .. ")")
                emit("  cf,af,of,zf,sf,pf = sub_flags(0, " .. val_str .. ", r, " .. ins.size .. ")")
                emit("  flags_valid = true")
                if reg_op then
                    emit("  " .. reg_op .. " = r")
                else
                    emit("  " .. mem_op.write .. "(mem, addr, r)")
                end
            elseif ins.op == "mul" or ins.op == "imul" then
                local acc = get_reg_name(0, ins.size)
                emit("  local result = " .. acc .. " * " .. val_str)
                if ins.size == 8 then
                    emit("  " .. get_reg_name(0, 16) .. " = band(result, 0xFFFF)")
                    emit("  cf = result > 0xFF")
                    emit("  of = cf")
                elseif ins.size == 16 then
                    emit("  " .. get_reg_name(0, 16) .. " = band(result, 0xFFFF)")
                    emit("  " .. get_reg_name(2, 16) .. " = band(rshift(result, 16), 0xFFFF)")
                    emit("  cf = rshift(result, 16) ~= 0")
                    emit("  of = cf")
                else
                    emit("  eax = band(result, 0xFFFFFFFF)")
                    emit("  edx = band(rshift(result, 32), 0xFFFFFFFF)")
                    emit("  cf = edx ~= 0")
                    emit("  of = cf")
                end
                emit("  flags_valid = true")
            elseif ins.op == "div" then
                if ins.size == 8 then
                    emit("  local dividend = " .. get_reg_name(0, 16))
                    emit("  if " .. val_str .. " == 0 then")
                    emit("    cpu.eip = eip")
                    emit("    return nil, 'div_by_zero'")
                    emit("  end")
                    emit("  al = band(dividend / " .. val_str .. ", 0xFF)")
                    emit("  ah = band(dividend % " .. val_str .. ", 0xFF)")
                elseif ins.size == 16 then
                    emit("  local dividend = bor(eax, lshift(edx, 16))")
                    emit("  if " .. val_str .. " == 0 then")
                    emit("    cpu.eip = eip")
                    emit("    return nil, 'div_by_zero'")
                    emit("  end")
                    emit("  ax = band(dividend / " .. val_str .. ", 0xFFFF)")
                    emit("  dx = band(dividend % " .. val_str .. ", 0xFFFF)")
                else
                    emit("  if " .. val_str .. " == 0 then")
                    emit("    cpu.eip = eip")
                    emit("    return nil, 'div_by_zero'")
                    emit("  end")
                    emit("  local dividend = eax + edx * 4294967296")
                    emit("  eax = math.floor(dividend / " .. val_str .. ") % 4294967296")
                    emit("  edx = math.floor(dividend % " .. val_str .. ")")
                end
            elseif ins.op == "test" then
                if ins.imm then
                    gen_alu_op(emit, "test", val_str, tostring(ins.imm), ins.size, "r")
                end
            end

            emit("  eip = eip + " .. ins.len)
        elseif ins.kind == "shift" then
            local reg_op, mem_op = get_rm_operand(ins.modrm, ins.size)
            local val_str, is_mem

            if reg_op then
                val_str = reg_op
            else
                is_mem = true
                emit("  local addr = " .. mem_op.addr)
                emit("  local val = " .. mem_op.read .. "(mem, addr)")
                val_str = "val"
            end

            local count_str = type(ins.count) == "string" and ins.count or tostring(ins.count)
            local mask = ins.size == 8 and "0xFF" or (ins.size == 16 and "0xFFFF" or "0xFFFFFFFF")
            local size_bits = tostring(ins.size)

            if ins.op == "shl" or ins.op == "sal" then
                emit("  local count = " .. count_str)
                emit("  local r = band(lshift(" .. val_str .. ", count), " .. mask .. ")")
                emit("  if count > 0 then")
                emit("    cf,af,of,zf,sf,pf = shl_flags(" .. val_str .. ", count, r, " .. size_bits .. ")")
                emit("    flags_valid = true")
                emit("  end")
                if is_mem then
                    emit("  " .. mem_op.write .. "(mem, addr, r)")
                else
                    emit("  " .. val_str .. " = r")
                end
            elseif ins.op == "shr" then
                emit("  local count = " .. count_str)
                emit("  local r = rshift(" .. val_str .. ", count)")
                emit("  if count > 0 then")
                emit("    cf,af,of,zf,sf,pf = shr_flags(" .. val_str .. ", count, r, " .. size_bits .. ")")
                emit("    flags_valid = true")
                emit("  end")
                if is_mem then
                    emit("  " .. mem_op.write .. "(mem, addr, r)")
                else
                    emit("  " .. val_str .. " = r")
                end
            elseif ins.op == "sar" then
                local sign_bit = ins.size == 8 and "0x80" or (ins.size == 16 and "0x8000" or "0x80000000")
                emit("  local count = " .. count_str)
                emit(
                    "  local r = band(" ..
                        val_str ..
                            ", " ..
                                sign_bit ..
                                    ") ~= 0 and bor(arshift(" ..
                                        val_str ..
                                            ", count), lshift(" ..
                                                mask ..
                                                    " - rshift(" ..
                                                        mask ..
                                                            ", count - 1), " ..
                                                                size_bits ..
                                                                    " - count)) or rshift(" .. val_str .. ", count)"
                )
                emit("  if count > 0 then")
                emit("    cf = band(rshift(" .. val_str .. ", count - 1), 1) ~= 0")
                emit("    of = false")
                emit("    zf = r == 0")
                emit("    sf = band(r, " .. sign_bit .. ") ~= 0")
                emit("    pf = parity8(r)")
                emit("    flags_valid = true")
                emit("  end")
                if is_mem then
                    emit("  " .. mem_op.write .. "(mem, addr, r)")
                else
                    emit("  " .. val_str .. " = r")
                end
            elseif ins.op == "rol" or ins.op == "ror" then
                emit("  local count = band(" .. count_str .. ", " .. (ins.size - 1) .. ")")
                if ins.op == "rol" then
                    emit(
                        "  local r = bor(lshift(" ..
                            val_str .. ", count), rshift(" .. val_str .. ", " .. ins.size .. " - count))"
                    )
                else
                    emit(
                        "  local r = bor(rshift(" ..
                            val_str .. ", count), lshift(" .. val_str .. ", " .. ins.size .. " - count))"
                    )
                end
                emit("  r = band(r, " .. mask .. ")")
                emit("  if count > 0 then")
                emit("    cf = band(r, 1) ~= 0")
                emit("    if count == 1 then")
                if ins.op == "rol" then
                    emit("      of = (band(r, " .. sign_bit .. ") ~= 0) ~= cf")
                else
                    emit(
                        "      of = band(rshift(r, " ..
                            (ins.size - 1) .. "), 1) ~= band(rshift(r, " .. (ins.size - 2) .. "), 1)"
                    )
                end
                emit("    end")
                emit("    flags_valid = true")
                emit("  end")
                if is_mem then
                    emit("  " .. mem_op.write .. "(mem, addr, r)")
                else
                    emit("  " .. val_str .. " = r")
                end
            end

            emit("  eip = eip + " .. ins.len)
        elseif ins.kind == "imul_rmi" then
            local reg_name = get_reg_name(ins.modrm.reg, ins.size)
            local reg_op, mem_op = get_rm_operand(ins.modrm, ins.size)

            if reg_op then
                emit("  local result = " .. reg_op .. " * " .. ins.imm)
            else
                emit("  local val = " .. mem_op.read .. "(mem, " .. mem_op.addr .. ")")
                emit("  local result = val * " .. ins.imm)
            end

            if ins.size == 16 then
                emit("  " .. reg_name .. " = band(result, 0xFFFF)")
                emit("  cf = band(rshift(result, 15), 1) ~= band(rshift(result, 16), 0xFFFF)")
            else
                emit("  " .. reg_name .. " = band(result, 0xFFFFFFFF)")
                emit("  cf = band(rshift(result, 31), 1) ~= band(rshift(result, 32), 0xFFFFFFFF)")
            end
            emit("  of = cf")
            emit("  flags_valid = true")
            emit("  eip = eip + " .. ins.len)
        elseif ins.kind == "imul_rm" then
            local reg_name = get_reg_name(ins.modrm.reg, ins.size)
            local reg_op, mem_op = get_rm_operand(ins.modrm, ins.size)

            if reg_op then
                emit("  local result = " .. reg_name .. " * " .. reg_op)
            else
                emit("  local val = " .. mem_op.read .. "(mem, " .. mem_op.addr .. ")")
                emit("  local result = " .. reg_name .. " * val")
            end

            if ins.size == 16 then
                emit("  " .. reg_name .. " = band(result, 0xFFFF)")
                emit("  cf = band(rshift(result, 15), 1) ~= band(rshift(result, 16), 0xFFFF)")
            else
                emit("  " .. reg_name .. " = band(result, 0xFFFFFFFF)")
                emit("  cf = band(rshift(result, 31), 1) ~= band(rshift(result, 32), 0xFFFFFFFF)")
            end
            emit("  of = cf")
            emit("  flags_valid = true")
            emit("  eip = eip + " .. ins.len)
        elseif ins.kind == "push_r" then
            local reg = get_reg_name(ins.reg, ins.size)
            local push_size = ins.size == 16 and 2 or 4
            emit("  esp = band(esp - " .. push_size .. ", 0xFFFFFFFF)")
            if ins.size == 16 then
                emit("  mem_write16(mem, esp, " .. reg .. ")")
            else
                emit("  mem_write32(mem, esp, " .. reg .. ")")
            end
            emit("  eip = eip + " .. ins.len)
        elseif ins.kind == "pop_r" then
            local reg = get_reg_name(ins.reg, ins.size)
            if ins.size == 16 then
                emit("  " .. reg .. " = mem_read16(mem, esp)")
                emit("  esp = band(esp + 2, 0xFFFFFFFF)")
            else
                emit("  " .. reg .. " = mem_read32(mem, esp)")
                emit("  esp = band(esp + 4, 0xFFFFFFFF)")
            end
            emit("  eip = eip + " .. ins.len)
        elseif ins.kind == "push_imm" then
            local push_size = ins.size == 16 and 2 or 4
            emit("  esp = band(esp - " .. push_size .. ", 0xFFFFFFFF)")
            if ins.size == 16 then
                emit("  mem_write16(mem, esp, " .. ins.imm .. ")")
            else
                emit("  mem_write32(mem, esp, " .. ins.imm .. ")")
            end
            emit("  eip = eip + " .. ins.len)
        elseif ins.kind == "loop" then
            local variants = {"loop", "loopz", "loopnz"}
            local target = pc + ins.len + ins.rel
            emit("  ecx = band(ecx - 1, 0xFFFFFFFF)")
            emit("  eip = eip + " .. ins.len)

            if ins.variant == 0 then
                emit("  if ecx ~= 0 then")
            elseif ins.variant == 1 then
                emit("  if ecx ~= 0 and zf then")
            else
                emit("  if ecx ~= 0 and not zf then")
            end

            emit("    eip = " .. target)
            serialize_flags(emit)
            emit("    cpu.eax,cpu.ecx,cpu.edx,cpu.ebx = eax,ecx,edx,ebx")
            emit("    cpu.esp,cpu.ebp,cpu.esi,cpu.edi = esp,ebp,esi,edi")
            emit("    cpu.eip = eip")
            emit("    cpu.cycles = cycles + 1")
            emit("    local n = blk.next_taken")
            emit("    if n then return n,'taken' end")
            emit("    return blk,'taken'")
            emit("  end")
            emit("  cycles = cycles + 1")
            ir.exit = "cond"
        elseif ins.kind == "jcc" then
            local cond_expr = gen_cond_check(ins.cond)
            local target = pc + ins.len + ins.rel
            emit("  eip = eip + " .. ins.len)
            emit("  if " .. cond_expr .. " then")
            emit("    eip = " .. target)
            serialize_flags(emit)
            emit("    cpu.eax,cpu.ecx,cpu.edx,cpu.ebx = eax,ecx,edx,ebx")
            emit("    cpu.esp,cpu.ebp,cpu.esi,cpu.edi = esp,ebp,esi,edi")
            emit("    cpu.eip = eip")
            emit("    cpu.cycles = cycles + 1")
            emit("    local n = blk.next_taken")
            emit("    if n then return n,'taken' end")
            emit("    return blk,'taken'")
            emit("  end")
            emit("  cycles = cycles + 1")
            ir.exit = "cond"
        elseif ins.kind == "cmovcc" then
            local cond_expr = gen_cond_check(ins.cond)
            local reg_name = get_reg_name(ins.modrm.reg, ins.size)
            local reg_op, mem_op = get_rm_operand(ins.modrm, ins.size)

            emit("  if " .. cond_expr .. " then")
            if reg_op then
                emit("    " .. reg_name .. " = " .. reg_op)
            else
                emit("    " .. reg_name .. " = " .. mem_op.read .. "(mem, " .. mem_op.addr .. ")")
            end
            emit("  end")
            emit("  eip = eip + " .. ins.len)
        elseif ins.kind == "jmp" then
            local target = pc + ins.len + ins.rel
            emit("  eip = " .. target)
            serialize_flags(emit)
            emit("  cpu.eax,cpu.ecx,cpu.edx,cpu.ebx = eax,ecx,edx,ebx")
            emit("  cpu.esp,cpu.ebp,cpu.esi,cpu.edi = esp,ebp,esi,edi")
            emit("  cpu.eip = eip")
            emit("  cpu.cycles = cycles + 1")
            emit("  local n = blk.next_taken")
            emit("  if n then return n,'taken' end")
            emit("  return blk,'taken'")
            ir.exit = "taken"
            break
        elseif ins.kind == "call" then
            local target = pc + ins.len + ins.rel
            emit("  esp = band(esp - 4, 0xFFFFFFFF)")
            emit("  mem_write32(mem, esp, eip + " .. ins.len .. ")")
            emit("  eip = " .. target)
            serialize_flags(emit)
            emit("  cpu.eax,cpu.ecx,cpu.edx,cpu.ebx = eax,ecx,edx,ebx")
            emit("  cpu.esp,cpu.ebp,cpu.esi,cpu.edi = esp,ebp,esi,edi")
            emit("  cpu.eip = eip")
            emit("  cpu.cycles = cycles + 5")
            emit("  local n = blk.next_taken")
            emit("  if n then return n,'taken' end")
            emit("  return blk,'taken'")
            ir.exit = "taken"
            break
        elseif ins.kind == "call_rm" then
            local reg_op, mem_op = get_rm_operand(ins.modrm, ins.size)
            
            emit("  local target")
            if reg_op then
                emit("  target = " .. reg_op)
            else
                emit("  target = " .. mem_op.read .. "(mem, " .. mem_op.addr .. ")")
            end
            
            emit("  esp = band(esp - 4, 0xFFFFFFFF)")
            emit("  mem_write32(mem, esp, eip + " .. ins.len .. ")")
            emit("  eip = target")
            serialize_flags(emit)
            emit("  cpu.eax,cpu.ecx,cpu.edx,cpu.ebx = eax,ecx,edx,ebx")
            emit("  cpu.esp,cpu.ebp,cpu.esi,cpu.edi = esp,ebp,esi,edi")
            emit("  cpu.eip = eip")
            emit("  cpu.cycles = cycles + 5")
            emit("  return blk,'call_rm'")
            ir.exit = "call_rm"
            break
        elseif ins.kind == "jmp_rm" then
            local reg_op, mem_op = get_rm_operand(ins.modrm, ins.size)
            
            emit("  local target")
            if reg_op then
                emit("  target = " .. reg_op)
            else
                emit("  target = " .. mem_op.read .. "(mem, " .. mem_op.addr .. ")")
            end
            
            emit("  eip = target")
            serialize_flags(emit)
            emit("  cpu.eax,cpu.ecx,cpu.edx,cpu.ebx = eax,ecx,edx,ebx")
            emit("  cpu.esp,cpu.ebp,cpu.esi,cpu.edi = esp,ebp,esi,edi")
            emit("  cpu.eip = eip")
            emit("  cpu.cycles = cycles + 1")
            emit("  return blk,'jmp_rm'")
            ir.exit = "jmp_rm"
            break

        elseif ins.kind == "push_rm" then
            local reg_op, mem_op = get_rm_operand(ins.modrm, ins.size)
            local push_size = ins.size == 16 and 2 or 4
            
            emit("  local val")
            if reg_op then
                emit("  val = " .. reg_op)
            else
                emit("  val = " .. mem_op.read .. "(mem, " .. mem_op.addr .. ")")
            end
            
            emit("  esp = band(esp - " .. push_size .. ", 0xFFFFFFFF)")
            if ins.size == 16 then
                emit("  mem_write16(mem, esp, val)")
            else
                emit("  mem_write32(mem, esp, val)")
            end
            emit("  eip = eip + " .. ins.len)

        elseif ins.kind == "setcc" then
            local cond_expr = gen_cond_check(ins.cond)
            local reg_op, mem_op = get_rm_operand(ins.modrm, 8)
            
            emit("  local val = " .. cond_expr .. " and 1 or 0")
            if reg_op then
                emit("  " .. reg_op .. " = val")
            else
                emit("  mem_write8(mem, " .. mem_op.addr .. ", val)")
            end
            emit("  eip = eip + " .. ins.len)
        elseif ins.kind == "ret" then
            emit("  eip = mem_read32(mem, esp)")
            emit("  esp = band(esp + 4, 0xFFFFFFFF)")
            serialize_flags(emit)
            emit("  cpu.eax,cpu.ecx,cpu.edx,cpu.ebx = eax,ecx,edx,ebx")
            emit("  cpu.esp,cpu.ebp,cpu.esi,cpu.edi = esp,ebp,esi,edi")
            emit("  cpu.eip = eip")
            emit("  cpu.cycles = cycles + 5")
            emit("  local n = ret_cache[eip]")
            emit("  if n then return n,'ret' end")
            emit("  return blk,'ret'")
            ir.exit = "ret"
            break
        elseif ins.kind == "ret_imm" then
            emit("  eip = mem_read32(mem, esp)")
            emit("  esp = band(esp + 4 + " .. ins.imm .. ", 0xFFFFFFFF)")
            serialize_flags(emit)
            emit("  cpu.eax,cpu.ecx,cpu.edx,cpu.ebx = eax,ecx,edx,ebx")
            emit("  cpu.esp,cpu.ebp,cpu.esi,cpu.edi = esp,ebp,esi,edi")
            emit("  cpu.eip = eip")
            emit("  cpu.cycles = cycles + 5")
            emit("  local n = ret_cache[eip]")
            emit("  if n then return n,'ret' end")
            emit("  return blk,'ret'")
            ir.exit = "ret"
            break
        elseif ins.kind == "string_op" or ins.kind == "rep_string" then
            local is_rep = ins.kind == "rep_string"
            local df_check = "band(cpu.eflags, FL_DF) ~= 0 and -1 or 1"
            local size_incr = ins.size == 8 and "1" or (ins.size == 16 and "2" or "4")

            if is_rep then
                emit("  local df = " .. df_check)
                emit("  while ecx > 0 do")
            else
                emit("  local df = " .. df_check)
            end

            if ins.op:match("^movs") then
                if ins.size == 8 then
                    emit("    mem_write8(mem, edi, mem_read8(mem, esi))")
                elseif ins.size == 16 then
                    emit("    mem_write16(mem, edi, mem_read16(mem, esi))")
                else
                    emit("    mem_write32(mem, edi, mem_read32(mem, esi))")
                end
                emit("    esi = band(esi + df * " .. size_incr .. ", 0xFFFFFFFF)")
                emit("    edi = band(edi + df * " .. size_incr .. ", 0xFFFFFFFF)")
            elseif ins.op:match("^stos") then
                local acc = get_reg_name(0, ins.size)
                if ins.size == 8 then
                    emit("    mem_write8(mem, edi, " .. acc .. ")")
                elseif ins.size == 16 then
                    emit("    mem_write16(mem, edi, " .. acc .. ")")
                else
                    emit("    mem_write32(mem, edi, " .. acc .. ")")
                end
                emit("    edi = band(edi + df * " .. size_incr .. ", 0xFFFFFFFF)")
            elseif ins.op:match("^lods") then
                local acc = get_reg_name(0, ins.size)
                if ins.size == 8 then
                    emit("    " .. acc .. " = mem_read8(mem, esi)")
                elseif ins.size == 16 then
                    emit("    " .. acc .. " = mem_read16(mem, esi)")
                else
                    emit("    " .. acc .. " = mem_read32(mem, esi)")
                end
                emit("    esi = band(esi + df * " .. size_incr .. ", 0xFFFFFFFF)")
            elseif ins.op:match("^scas") then
                local acc = get_reg_name(0, ins.size)
                if ins.size == 8 then
                    emit("    local val = mem_read8(mem, edi)")
                elseif ins.size == 16 then
                    emit("    local val = mem_read16(mem, edi)")
                else
                    emit("    local val = mem_read32(mem, edi)")
                end
                emit(
                    "    local r = band(" ..
                        acc ..
                            " - val, " ..
                                (ins.size == 8 and "0xFF" or (ins.size == 16 and "0xFFFF" or "0xFFFFFFFF")) .. ")"
                )
                emit("    cf,af,of,zf,sf,pf = sub_flags(" .. acc .. ", val, r, " .. ins.size .. ")")
                emit("    flags_valid = true")
                emit("    edi = band(edi + df * " .. size_incr .. ", 0xFFFFFFFF)")
            elseif ins.op:match("^cmps") then
                if ins.size == 8 then
                    emit("    local src = mem_read8(mem, esi)")
                    emit("    local dst = mem_read8(mem, edi)")
                elseif ins.size == 16 then
                    emit("    local src = mem_read16(mem, esi)")
                    emit("    local dst = mem_read16(mem, edi)")
                else
                    emit("    local src = mem_read32(mem, esi)")
                    emit("    local dst = mem_read32(mem, edi)")
                end
                emit(
                    "    local r = band(src - dst, " ..
                        (ins.size == 8 and "0xFF" or (ins.size == 16 and "0xFFFF" or "0xFFFFFFFF")) .. ")"
                )
                emit("    cf,af,of,zf,sf,pf = sub_flags(src, dst, r, " .. ins.size .. ")")
                emit("    flags_valid = true")
                emit("    esi = band(esi + df * " .. size_incr .. ", 0xFFFFFFFF)")
                emit("    edi = band(edi + df * " .. size_incr .. ", 0xFFFFFFFF)")
            end

            if is_rep then
                emit("    ecx = ecx - 1")

                if ins.prefix == "repne" and (ins.op:match("^scas") or ins.op:match("^cmps")) then
                    emit("    if zf then break end")
                elseif ins.prefix == "rep" and (ins.op:match("^scas") or ins.op:match("^cmps")) then
                    emit("    if not zf then break end")
                end

                emit("    cycles = cycles + 1")
                emit("    if cycles >= slice_end then")
                serialize_flags(emit)
                emit("      cpu.eax,cpu.ecx,cpu.edx,cpu.ebx = eax,ecx,edx,ebx")
                emit("      cpu.esp,cpu.ebp,cpu.esi,cpu.edi = esp,ebp,esi,edi")
                emit("      cpu.eip = eip")
                emit("      cpu.cycles = cycles")
                emit("      return nil,'yield'")
                emit("    end")
                emit("  end")
            end

            emit("  eip = eip + " .. ins.len)
        elseif ins.kind == "int" then
            serialize_flags(emit)
            emit("  cpu.eax,cpu.ecx,cpu.edx,cpu.ebx = eax,ecx,edx,ebx")
            emit("  cpu.esp,cpu.ebp,cpu.esi,cpu.edi = esp,ebp,esi,edi")
            emit("  cpu.eip = eip")
            emit("  cpu.cycles = cycles")
            emit("  cpu.int_num = " .. ins.num)
            emit("  return nil,'int'")
            ir.exit = "trap"
            break
        else
            serialize_flags(emit)
            emit("  cpu.eax,cpu.ecx,cpu.edx,cpu.ebx = eax,ecx,edx,ebx")
            emit("  cpu.esp,cpu.ebp,cpu.esi,cpu.edi = esp,ebp,esi,edi")
            emit("  cpu.eip = eip")
            emit("  cpu.cycles = cycles")
            emit("  cpu.trap_opcode = " .. (ins.op or 0))
            emit("  return nil,'trap'")
            ir.exit = "trap"
            break
        end

        pc = pc + ins.len
        ins_count = ins_count + 1
    end

    if not ir.exit then
        serialize_flags(emit)
        emit("  cpu.eax,cpu.ecx,cpu.edx,cpu.ebx = eax,ecx,edx,ebx")
        emit("  cpu.esp,cpu.ebp,cpu.esi,cpu.edi = esp,ebp,esi,edi")
        emit("  cpu.eip = eip")
        emit("  cpu.cycles = cycles")
        emit("  local n = blk.next_fall")
        emit("  if n then return n,'fall' end")
        emit("  return blk,'fall'")
        ir.exit = "fall"
    end

    emit(" end")
    emit("end")

    local code = table.concat(src, "\n")
    local factory, err = loadstring(code)
    if not factory then
        error("Compilation error at " .. string.format("0x%X", start) .. ": " .. tostring(err) .. "\n" .. code)
    end

    local blk = {ir = ir, next_taken = nil, next_fall = nil}
    blk.fn = factory()(cpu, mem, blk, ret_cache)
    block_cache[start] = blk
    return blk
end

local function run(cpu, mem, slice_end)
    local blk, last_blk, last_exit = nil, nil, nil

    while true do
        if not blk then
            blk = compile_block(cpu, mem)
        end

        for p, v in pairs(blk.ir.pages) do
            if page_version[p] ~= v then
                blk = nil
                goto continue
            end
        end

        local next, exit = blk.fn(slice_end)

        if last_blk and exit ~= "yield" and exit ~= "trap" and exit ~= "int" then
            if last_exit == "taken" or last_exit == "fall" then
                last_blk["next_" .. last_exit] = blk
            end
        end

        if exit == "ret" and next then
            ret_cache[cpu.eip] = next
        end

        if exit == "yield" then
            return "yield"
        end

        if exit == "trap" then
            return "trap", cpu.trap_opcode
        end

        if exit == "int" then
            return "int", cpu.int_num
        end

        if exit == "div_by_zero" then
            return "exception", "division_by_zero"
        end

        last_blk, last_exit = blk, exit
        blk = next

        ::continue::
    end
end

local function disassemble(cpu, mem, count)
    count = count or 10
    local ip = cpu.eip
    local lines = {}

    for i = 1, count do
        local ins = decode(cpu, mem, ip)
        local line = string.format("0x%08X: %s", ip, ins.kind)
        table.insert(lines, line)
        ip = ip + ins.len
        if ins.kind == "trap" then
            break
        end
    end

    return table.concat(lines, "\n")
end

return {
    run = run,
    compile_block = compile_block,
    disassemble = disassemble,
    block_cache = block_cache,
    ret_cache = ret_cache,
    page_version = page_version,
    mem_read8 = mem_read8,
    mem_read16 = mem_read16,
    mem_read32 = mem_read32,
    mem_write8 = mem_write8,
    mem_write16 = mem_write16,
    mem_write32 = mem_write32,
    add_flags = add_flags,
    sub_flags = sub_flags,
    logic_flags = logic_flags,
    shl_flags = shl_flags,
    shr_flags = shr_flags,
    FL_CF = FL_CF,
    FL_PF = FL_PF,
    FL_AF = FL_AF,
    FL_ZF = FL_ZF,
    FL_SF = FL_SF,
    FL_TF = FL_TF,
    FL_IF = FL_IF,
    FL_DF = FL_DF,
    FL_OF = FL_OF
}
