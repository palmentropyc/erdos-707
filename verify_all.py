#!/usr/bin/env python3
"""
Primary verification script (Method 1) for Erdős Problem #707 partial results:
  - Theorem 1: Sidon criterion for A_k = {1,2,4,8,k}, exclusion of q=4 (v=21) and q=6 (v=43),
    exact divisibility check for |d-c| <= 8 vs sharpness at |d-c| = 9 (k*=7681 in q=8, v=73).
  - Theorem 2: High binary/NAF weight forbidden family k_{3s} = (4^{3s}-1)/3 (s=1..12),
    9 does not divide q^2+q+1, and essentiality of 3 | k via k=91=273/3 in q=16 (v=273).
  - Theorem 3: Exact F_2[u] trace polynomial P_k(u) recurrence, zero criterion P_k=0 <=> k=2^r,
    exact degree formula deg(P_k) = 2^{v_2(k)}*(t-1)/2, valuation v_u(P_t) >= ceil(t/3), and
    deg(P_tilde_k) <= floor((t-3)/6) for all k = 1..250.
  - Theorem 4: Exact F_2[u] squarefree + distinct-degree factorization and complete Singer
    embeddability classification for ALL 51 Sidon integers k in [13, 65] across ALL prime
    power orders q < infinity (including unique q=8 for k=37, exact q in {8,32} for k=55,
    and unique q=512, v=262657 for k=59).
  - Positive controls and negative controls (must fail for the right reason).

Pure Python 3 standard library only; zero `assert` statements.
"""

import math
import sys
import time


# ---------------------------------------------------------------------------
# Basic arithmetic and Sidon / NAF helpers
# ---------------------------------------------------------------------------

def is_sidon_5(k):
    A = [1, 2, 4, 8, k]
    if len(set(A)) < 5:
        return False
    diffs = {abs(A[i] - A[j]) for i in range(5) for j in range(i + 1, 5)}
    return len(diffs) == 10


def naf_weight(n):
    """Non-adjacent form (signed binary) Hamming weight of positive integer n."""
    w = 0
    x = n
    while x > 0:
        if x & 1:
            z = 2 - (x & 3)  # +1 if x%4==1, -1 if x%4==3
            x -= z
            w += 1
        x >>= 1
    return w


def is_pds_mod_v(B, v):
    """Verify directly from the definition that B is a perfect difference set mod v."""
    Bmod = {x % v for x in B}
    if len(Bmod) != len(B):
        return False, "duplicate residues mod v"
    k = len(Bmod)
    if k * (k - 1) != v - 1:
        return False, f"size mismatch: {k}*({k}-1) != {v}-1"
    diffs = set()
    blist = list(Bmod)
    for i in range(k):
        for j in range(k):
            if i == j:
                continue
            d = (blist[i] - blist[j]) % v
            if d == 0 or d in diffs:
                return False, f"repeated or zero difference {d}"
            diffs.add(d)
    if len(diffs) != v - 1:
        return False, f"only {len(diffs)} differences"
    return True, "ok"


def prime_factors(n):
    facs = []
    d = 2
    x = n
    while d * d <= x:
        if x % d == 0:
            facs.append(d)
            while x % d == 0:
                x //= d
        d += 1 if d == 2 else 2
    if x > 1:
        facs.append(x)
    return facs


# ---------------------------------------------------------------------------
# F_2[u] polynomial arithmetic (bitmasks: bit j = coeff of u^j)
# ---------------------------------------------------------------------------

def poly_deg(a):
    return a.bit_length() - 1


def poly_mul(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        a <<= 1
        b >>= 1
    return r


def poly_divmod(a, b):
    if b == 0:
        raise ZeroDivisionError("division by zero in F_2[u]")
    q = 0
    db = poly_deg(b)
    while poly_deg(a) >= db:
        sh = poly_deg(a) - db
        q ^= (1 << sh)
        a ^= b << sh
    return q, a


def poly_mod(a, b):
    _, r = poly_divmod(a, b)
    return r


def poly_gcd(a, b):
    while b:
        a, b = b, poly_mod(a, b)
    return a


def poly_powmod(base, exp, mod):
    res = 1
    base = poly_mod(base, mod)
    while exp:
        if exp & 1:
            res = poly_mod(poly_mul(res, base), mod)
        base = poly_mod(poly_mul(base, base), mod)
        exp >>= 1
    return res


def poly_sqfree_radical(f):
    """Squarefree radical of f in F_2[u]."""
    if f <= 1:
        return f
    df = 0
    for i in range(1, f.bit_length(), 2):
        if (f >> i) & 1:
            df |= (1 << (i - 1))
    if df == 0:
        rt = 0
        for i in range(0, f.bit_length(), 2):
            if (f >> i) & 1:
                rt |= (1 << (i // 2))
        return poly_sqfree_radical(rt)
    g = poly_gcd(f, df)
    q, _ = poly_divmod(f, g)
    rg = poly_sqfree_radical(g)
    gg = poly_gcd(q, rg)
    rg_clean, _ = poly_divmod(rg, gg)
    return poly_mul(q, rg_clean)


def distinct_degree_factors(f):
    """
    Strip u and (u+1) from the squarefree radical of f in F_2[u],
    then return [(deg, count, product_poly)] for all remaining irreducible factors.
    """
    rad = poly_sqfree_radical(f)
    while rad > 1 and (rad & 1) == 0:
        rad >>= 1
    if rad > 1 and bin(rad).count("1") % 2 == 0:
        rad, _ = poly_divmod(rad, 3)  # u + 1
    res = []
    d = 1
    while rad > 1 and d <= poly_deg(rad):
        xp = poly_powmod(2, 1 << d, rad) ^ 2
        g = poly_gcd(rad, xp)
        if g > 1:
            cnt = poly_deg(g) // d
            res.append((d, cnt, g))
            rad, _ = poly_divmod(rad, g)
        d += 1
    return res


def poly_str(a):
    terms = []
    for i in range(a.bit_length() - 1, -1, -1):
        if (a >> i) & 1:
            terms.append("1" if i == 0 else ("u" if i == 1 else f"u^{i}"))
    return " + ".join(terms) if terms else "0"


def check_irred_factor_singer(f_irred, m, k):
    """
    Given an irreducible polynomial f_irred of degree m over F_2 (defining F_{2^m} = F_2[u]/(f_irred)),
    test exact Singer embeddability of A_k = {1,2,4,8,k} via x^3 + u*x + u = 0.
    Returns (is_embedded, reason_string).
    """
    q = 1 << m
    v = q * q + q + 1
    if (k % v) in {0, 1, 2, 4, 8}:
        return False, "k collides with {0,1,2,4,8} mod v"

    def fm_mul(a, b):
        r = 0
        while b:
            if b & 1:
                r ^= a
            a <<= 1
            if a & q:
                a ^= f_irred
            b >>= 1
        return r

    u = 2  # generator u of F_2[u]/(f_irred)

    def r_mul(A, B):
        a0, a1, a2 = A
        b0, b1, b2 = B
        c0 = fm_mul(a0, b0)
        c1 = fm_mul(a0, b1) ^ fm_mul(a1, b0)
        c2 = fm_mul(a0, b2) ^ fm_mul(a1, b1) ^ fm_mul(a2, b0)
        c3 = fm_mul(a1, b2) ^ fm_mul(a2, b1)
        c4 = fm_mul(a2, b2)
        c2 ^= fm_mul(u, c4)
        c1 ^= fm_mul(u, c4) ^ fm_mul(u, c3)
        c0 ^= fm_mul(u, c3)
        return (c0, c1, c2)

    def r_pow(A, e):
        r = (1, 0, 0)
        while e:
            if e & 1:
                r = r_mul(r, A)
            A = r_mul(A, A)
            e >>= 1
        return r

    x = (0, 1, 0)
    xq = r_pow(x, q)
    if xq == x:
        return False, "reducible (splits)"
    xq2 = r_pow(xq, q)
    xq3 = r_pow(xq2, q)
    if xq3 != x:
        return False, "reducible (linear*quad)"

    # Verify projective order of x is v = q^2 + q + 1
    xv = r_pow(x, v)
    if xv[1] != 0 or xv[2] != 0:
        return False, "x^v not in F_q"
    for p in prime_factors(v):
        xd = r_pow(x, v // p)
        if xd[1] == 0 and xd[2] == 0:
            return False, f"proj order divides v/{p}"

    # Verify Tr(x^j) == 0 for j in {1, 2, 4, 8, k}
    for j in (1, 2, 4, 8, k):
        xj = r_pow(x, j)
        xjq = r_pow(xj, q)
        xjq2 = r_pow(xjq, q)
        tr = (xj[0] ^ xjq[0] ^ xjq2[0], xj[1] ^ xjq[1] ^ xjq2[1], xj[2] ^ xjq[2] ^ xjq2[2])
        if tr != (0, 0, 0):
            return False, f"Tr(x^{j}) != 0"
    return True, f"EMBEDDED at q={q} (m={m}, v={v}, f={poly_str(f_irred)})"


def main():
    t0 = time.time()
    failures = []

    def check(cond, msg):
        if not cond:
            failures.append(msg)
            print(f"[FAIL] {msg}")
        else:
            print(f"[PASS] {msg}")

    print("=== PART 1: THEOREM 1 (SIDON CRITERION, q>=8, SHARP |d-c|<=8 THRESHOLD) ===")
    # 1a. Sidon criterion for k in 0..1000
    sidon_ok = all(is_sidon_5(k) == (k == 13 or k >= 16) for k in range(1001))
    check(sidon_ok, "Sidon criterion for A_k = {1,2,4,8,k} (0<=k<=1000): Sidon iff k=13 or k>=16")

    # 1b. Small even orders q=4 (v=21) and q=6 (v=43)
    # At v=21: 1 - 16 == 6 == 8 - 2 (mod 21). At v=43: 2^7 = 128 == -1 (mod 43) => 42 - 41 == 1 == 2 - 1
    check((1 - 16) % 21 == (8 - 2) % 21 and pow(2, 7, 43) == 42 and (42 - (2 * 42) % 43) % 43 == 1,
          "Direct exclusion of q=4 (v=21) and q=6 (v=43) from 2B=B")

    # 1c. No v = q^2+q+1 (q>=8 even) divides 2^r - 1 for 1 <= r <= 8, while v=73 divides 2^9 - 1
    even_vs = {q * q + q + 1 for q in range(8, 200, 2)}
    div_1_8 = [r for r in range(1, 9) if any(((1 << r) - 1) % v == 0 for v in even_vs)]
    check(len(div_1_8) == 0 and ((1 << 9) - 1) % 73 == 0,
          "Exact threshold: no v=q^2+q+1 (q>=8 even) divides 2^r-1 for 1<=r<=8; first hit r=9, v=73")

    # 1d. Sharpness witnesses at |d-c|=9: k* = 7681 = 2^13 + 2^0 - 2^9 (0<=d-b<=3) and k = 527 = 2^9 + 2^4 - 2^0
    B8 = [1, 2, 4, 8, 16, 32, 64, 55, 37]
    ok_b8, msg_b8 = is_pds_mod_v(B8, 73)
    check(ok_b8 and is_sidon_5(527) and is_sidon_5(7681)
          and (527 % 73) == 16 and (7681 % 73) == 16
          and {1, 2, 4, 8, 16}.issubset(set(B8)),
          f"Sharpness witnesses k*=7681=2^13+2^0-2^9 and k=527=2^9+2^4-2^0: Sidon, embed injectively in order-8 PDS mod 73 ({msg_b8})")

    print("\n=== PART 2: THEOREM 2 (HIGH BINARY/NAF WEIGHT FAMILY k_{3s}=(4^{3s}-1)/3) ===")
    # 2a. 9 never divides q^2 + q + 1
    mod9_ok = all((q * q + q + 1) % 9 != 0 for q in range(9))
    check(mod9_ok, "9 does not divide q^2 + q + 1 for any integer q (so 3 || v whenever 3 | v)")

    # 2b. Verify k_{3s} for s = 1..12
    fam2_ok = True
    for s in range(1, 13):
        k3s = ((4 ** (3 * s)) - 1) // 3
        if not (is_sidon_5(k3s) and bin(k3s).count("1") == 3 * s and naf_weight(k3s) == 3 * s and k3s % 3 == 0):
            fam2_ok = False
    check(fam2_ok, "Family II k_{3s}=(4^{3s}-1)/3 (s=1..12): Sidon, binary weight = NAF weight = 3s, 3 | k_{3s}")

    # 2c. Sharpness contrast: k = 91 = 273/3 embeds in order-16 Singer PDS mod 273
    # Construct order-16 PDS from F_{2^{12}} with primitive poly x^{12} + x^6 + x^4 + x + 1 (4179)
    mod12 = 4179
    def m12(a, b):
        r = 0
        while b:
            if b & 1:
                r ^= a
            a <<= 1
            if a & 4096:
                a ^= mod12
            b >>= 1
        return r
    def p12(a, e):
        r = 1
        while e:
            if e & 1:
                r = m12(r, a)
            a = m12(a, a)
            e >>= 1
        return r
    B16_0 = []
    cur = 1
    for j in range(273):
        a16 = p12(cur, 16)
        a256 = p12(a16, 16)
        if (cur ^ a16 ^ a256) == 0:
            B16_0.append(j)
        cur = m12(cur, 2)
    # Find a unit dilate B16 = d * B16_0 containing {1, 2, 4, 8, 91}
    B16_found = None
    for inv_d in B16_0:
        if math.gcd(inv_d, 273) == 1:
            d = pow(inv_d, -1, 273)
            cand = sorted((d * x) % 273 for x in B16_0)
            if {1, 2, 4, 8, 91}.issubset(set(cand)):
                B16_found = cand
                break
    ok_b16, msg_b16 = is_pds_mod_v(B16_found, 273) if B16_found else (False, "not found")
    check(ok_b16 and is_sidon_5(91),
          f"Sharpness contrast k=91=273/3: Sidon, embeds in verified order-16 PDS mod 273 ({msg_b16})")

    print("\n=== PART 3: THEOREM 3 (F_2[u] TRACE POLYNOMIAL P_k(u) & EXACT DEGREE LAW) ===")
    P = [1, 0, 0]
    for k in range(3, 251):
        P.append((P[k - 2] ^ P[k - 3]) << 1)

    deg_law_ok = True
    val_law_ok = True
    for k in range(1, 251):
        if (k & (k - 1)) == 0:
            if P[k] != 0:
                deg_law_ok = False
        else:
            a = 0
            t = k
            while t % 2 == 0:
                t //= 2
                a += 1
            exp_deg = (1 << a) * ((t - 1) // 2)
            if poly_deg(P[k]) != exp_deg:
                deg_law_ok = False
            # Also check P_{2j} == P_j^2
            if k <= 125 and P[2 * k] != poly_mul(P[k], P[k]):
                deg_law_ok = False
            # Check valuation of odd part P_t
            if a == 0:
                vu = (P[t] & -P[t]).bit_length() - 1
                if vu < (t + 2) // 3:
                    val_law_ok = False
                if (poly_deg(P[t]) - vu) > (t - 3) // 6:
                    val_law_ok = False
    check(deg_law_ok, "Exact degree law for all 1<=k<=250: P_k=0 iff k=2^r; deg(P_k)=2^{v_2(k)}(t-1)/2; P_{2k}=P_k^2")
    check(val_law_ok, "Valuation bound for all odd 3<=t<=249: v_u(P_t) >= ceil(t/3) and deg(P_tilde_t) <= floor((t-3)/6)")

    print("\n=== PART 4: THEOREM 4 (COMPLETE EXACT SINGER CLASSIFICATION FOR 13<=k<=65) ===")
    # 4a. Infinite 2-adic forbidden odd parts t where all factors of P_tilde_t have degree <= 2
    triv_odd_parts = [3, 5, 7, 9, 11, 13, 15, 17, 19, 23, 25, 29, 31, 49, 57, 61, 121]
    triv_ok = True
    for t in triv_odd_parts:
        degs = distinct_degree_factors(P[t])
        if any(d >= 3 for d, _, _ in degs):
            triv_ok = False
    check(triv_ok, f"All 17 odd parts t in {triv_odd_parts} have all irred factors of P_tilde_t of degree <= 2 (infinite 2-adic forbidden family)")

    # 4b. Complete classification for all 51 Sidon k in [13, 65] (k=13 and 16<=k<=65)
    embedded_nonpow2 = {}
    pow2_list = []
    forbidden_list = []
    multi_factor_hit = False
    for k in range(13, 66):
        if not is_sidon_5(k):
            continue
        if (k & (k - 1)) == 0:
            pow2_list.append(k)
            continue
        t = k
        while t % 2 == 0:
            t //= 2
        degs = distinct_degree_factors(P[t])
        orders = []
        for d, cnt, g in degs:
            if d < 3:
                continue
            if cnt != 1:
                multi_factor_hit = True
                continue
            ok, msg = check_irred_factor_singer(g, d, k)
            if ok:
                orders.append((1 << d, g))
        if orders:
            embedded_nonpow2[k] = orders
        else:
            forbidden_list.append(k)

    check(not multi_factor_hit, "Every irreducible factor degree d>=3 of P_tilde_t for k in [13,65] has multiplicity 1 (unique factor)")
    check(pow2_list == [16, 32, 64] and len(forbidden_list) == 45 and sorted(embedded_nonpow2.keys()) == [37, 55, 59],
          f"Exact classification of all 51 Sidon k in [13,65]: 3 powers of 2, 45 forbidden, 3 embedded ({sorted(embedded_nonpow2.keys())})")

    # Print exact witness details for k = 37, 55, 59
    for k in [37, 55, 59]:
        info = [(q, q * q + q + 1, poly_str(f)) for q, f in embedded_nonpow2[k]]
        print(f"  k={k}: exact Singer orders (q, v, f_irred) = {info}")
    check([q for q, _ in embedded_nonpow2[37]] == [8]
          and [q for q, _ in embedded_nonpow2[55]] == [8, 32]
          and [q for q, _ in embedded_nonpow2[59]] == [512]
          and 512 == (1 << ((59 - 3) // 6)),
          "Exact order sets confirmed: k=37 -> {8}; k=55 -> {8, 32}; k=59 -> {512} (achieves sharp bound 2^floor((t-3)/6))")

    print("\n=== PART 5: POSITIVE & NEGATIVE CONTROLS ===")
    # Positive control: check Alexeev-Mixon k=13 has zero Singer embeddings and Type I collision 16 - 13 = 4 - 1
    check(13 in forbidden_list and (16 - 13) == (4 - 1),
          "Positive control: Alexeev-Mixon k=13 is in forbidden_list and satisfies 16 - 13 = 4 - 1")
    # Negative control 1: tampered degree law deg(P_{2m+1}) = m + 1 must fail at k=3
    check(poly_deg(P[3]) != 2,
          f"Negative control 1 (tampered deg(P_3)=2): actual deg(P_3)={poly_deg(P[3])} != 2 (rejected as expected)")
    # Negative control 2: tampered threshold claim "|d-c| <= 9 forbids A_k" is refuted by k*=7681 in B8 mod 73
    k_star = (1 << 13) + (1 << 0) - (1 << 9)
    refuted_9 = (k_star == 7681) and is_sidon_5(k_star) and ok_b8 and {1, 2, 4, 8, k_star % 73}.issubset(set(B8))
    check(refuted_9,
          "Negative control 2 (tampered threshold |d-c|<=9): refuted by explicit embedding of A_7681 in order-8 PDS mod 73")
    # Negative control 3: broken candidate {1,2,4,8,16} mod 21 must fail is_pds_mod_v
    ok_bad21, msg_bad21 = is_pds_mod_v([1, 2, 4, 8, 16], 21)
    check(not ok_bad21,
          f"Negative control 3 (non-PDS {{1,2,4,8,16}} mod 21): rejected ({msg_bad21})")

    dt = time.time() - t0
    print(f"\nCompleted in {dt:.3f}s | Failures: {len(failures)}")
    if failures:
        sys.exit(1)


if __name__ == "__main__":
    main()
