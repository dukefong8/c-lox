// Number text formatting matching C printf("%g").

import std;
import math;

// --- numbers, printed like C's printf("%g") ------------------------------

fn pow10_int(e: i64) -> f64 {
    var p = 1.0;
    if e >= 0 {
        for i in e { p *= 10.0; }
    } else {
        for i in -e { p *= 0.1; }
    }
    return p;
}

// Append %g of x to out, using the default precision of 6.
fn f64_is_negative(x: f64) -> bool {
    let a: f64[1] = [x];
    let b = bytes_of(a);
    return (b[7] & 0x80) != 0;
}

fn format_g(out: u8[>..]&, x: f64) {
    if x != x {
        // glibc prints the sign of NaN; hardware division produces the
        // negative quiet NaN.
        if f64_is_negative(x) { out.append("-nan"); } else { out.append("nan"); }
        return;
    }
    if x - x != 0.0 {
        if x < 0.0 { out.append("-inf"); } else { out.append("inf"); }
        return;
    }
    if x == 0.0 {
        // -0.0 keeps its sign; 1/x is -inf for -0.0.
        if 1.0 / x < 0.0 { out.append("-0"); } else { out.append("0"); }
        return;
    }
    var ax = x;
    if x < 0.0 {
        out.push('-');
        ax = -x;
    }
    // Format with enough fixed decimals to recover at least seven
    // significant digits exactly, then round to six significant digits.
    let approx_e = floor(log10(ax)) as i64;
    var decimals: i64 = 12 - approx_e;
    if decimals < 0 { decimals = 0; }
    var fixed: u8[>..] = [];
    format_flt(fixed, ax, decimals);

    var pt: i64 = fixed.len;
    var first: i64 = -1;
    var idx: i64 = 0;
    while idx < fixed.len {
        let c = fixed[idx];
        if c == '.' {
            pt = idx;
        } else if first < 0 && c != '0' {
            first = idx;
        }
        idx += 1;
    }
    var e: i64 = 0;
    if first < 0 {
        e = 0;
    } else if first < pt {
        e = pt - first - 1;
    } else {
        e = pt - first;
    }

    var digits: u8[6] = ['0'; 6];
    var k: i64 = 0;
    var i = if first < 0 { 0 } else { first };
    while i < fixed.len && k < 6 {
        let c = fixed[i];
        if c >= '0' && c <= '9' {
            digits[k] = c;
            k += 1;
        }
        i += 1;
    }
    while k < 6 {
        digits[k] = '0';
        k += 1;
    }
    while i < fixed.len && fixed[i] == '.' { i += 1; }
    var round_up = false;
    if i < fixed.len {
        if fixed[i] > '5' {
            round_up = true;
        } else if fixed[i] == '5' {
            // Round half to even: a tie rounds up only when the last kept
            // digit is odd, and any later nonzero digit breaks the tie.
            round_up = (digits[5] as i32) % 2 == 1;
            var d = i + 1;
            while d < fixed.len {
                if fixed[d] >= '1' && fixed[d] <= '9' {
                    round_up = true;
                    break;
                }
                d += 1;
            }
        }
    }
    if round_up {
        var j = 6;
        loop {
            if j == 0 {
                var q = 0;
                while q < 6 { digits[q] = '0'; q += 1; }
                digits[0] = '1';
                e += 1;
                break;
            }
            j -= 1;
            if digits[j] != '9' {
                digits[j] = ((digits[j] as i32) + 1) as u8;
                break;
            }
            digits[j] = '0';
        }
    }
    if e < -4 || e >= 6 {
        // scientific: mantissa with trailing zeros stripped
        var frac: u8[>..] = [];
        frac.push(digits[0]);
        var has_frac = false;
        for i in 1..6 { if digits[i] != '0' { has_frac = true; } }
        if has_frac {
            frac.push('.');
            var last = 6;
            while last > 1 && digits[last - 1] == '0' { last--; }
            for i in 1..last { frac.push(digits[i]); }
        }
        out.append(frac);
        out.push('e');
        if e < 0 { out.push('-'); } else { out.push('+'); }
        var ae = e;
        if ae < 0 { ae = -ae; }
        if ae >= 100 {
            format_int(out, ae, 10, 3, '0');
        } else {
            format_int(out, ae, 10, 2, '0');
        }
        return;
    }
    // fixed form
    if e >= 0 {
        let point = e + 1;
        if point >= 6 {
            for i in 0..6 { out.push(digits[i]); }
        } else {
            for i in 0..point { out.push(digits[i]); }
            var last = 6;
            while last > point && digits[last - 1] == '0' { last--; }
            if last > point {
                out.push('.');
                for i in point..last { out.push(digits[i]); }
            }
        }
    } else {
        out.append("0.");
        for i in -e - 1 { out.push('0'); }
        var last = 6;
        while last > 0 && digits[last - 1] == '0' { last--; }
        for i in 0..last { out.push(digits[i]); }
    }
}
