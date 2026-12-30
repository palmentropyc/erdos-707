#!/usr/bin/env python3
"""
Independent verification script for Erdős Problem #707 partial results.

Completely independent of verify_all.py: does NOT use the trace-polynomial
recurrence P_k(u), the parameter u = a^3/b^2, or F_2[u] factorization.
Instead it:
  1. Directly constructs Singer perfect difference sets for all prime powers
     q in {3, 4, 5, 7, 8, 9, 11, 16, 32, 64} from primitive polynomials of
     F_{q^3} and verifies every base set B_0 from the raw PDS definition.
  2. Exhaustively enumerates ALL affine copies d*B_0 + s (gcd(d, v) = 1)
     containing {1, 2, 4, 8} WITHOUT assuming Baer's theorem, independently
     confirming:
       - zero embeddings at all odd orders q in {3, 5, 7, 9, 11} and at q = 4;
       - automatic invariance 2B = B and 0 not in B at q in {8, 16, 32, 64};
       - exact agreement with the classification of all 51 Sidon k in [13, 65]
         and the sharpness witnesses k = 527 (q = 8) and k = 91 (q = 16).
  3. Directly verifies the k = 59, q = 512 (v = 262,657) Singer witness inside
     F_{2^27} = F_2[z]/(M(z)) using Rabin's irreducibility test, exact
     projective order verification, and direct Frobenius trace computation.
  4. Runs independent positive and negative controls.

Pure Python 3 standard library. Contains zero `assert` statements.
"""

import math
import sys
import time


# ---------------------------------------------------------------------------
# Basic combinatorial checks (from raw definitions)
# ---------------------------------------------------------------------------

def is_sidon(S):
    """Direct O(|S|^2) check that all unordered pair sums in S are distinct."""
    sums = set()
    L = list(S)
    for i in range(len(L)):
        for j in range(i, len(L)):
            s = L[i] + L[j]
            if s in sums:
                return False
            sums.add(s)
    return True


def is_pds(B, v):
    """Direct check that B is a perfect difference set mod v."""
    B_mod = [x % v for x in B]
    if len(set(B_mod)) != len(B_mod):
        return False, "duplicate residue"
    m = len(B_mod)
    if m * (m - 1) != v - 1:
        return False, f"wrong cardinality {m} for v={v}"
    seen = [False] * v
    for a in B_mod:
        for b in B_mod:
            if a == b:
                continue
            d = (a - b) % v
            if d == 0 or seen[d]:
                return False, f"repeated difference {d}"
            seen[d] = True
    if not all(seen[1:]):
        return False, "missing nonzero difference"
    return True, "ok"


def prime_factors_trial(n):
    facs = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            facs.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        facs.append(n)
    return facs


# ---------------------------------------------------------------------------
# Direct F_{2^n} Singer construction (for even q = 2^m)
# ---------------------------------------------------------------------------

def gf2_poly_mul(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        a <<= 1
        b >>= 1
    return r


def gf2_poly_mod(a, m):
    dm = m.bit_length() - 1
    while a and a.bit_length() - 1 >= dm:
        a ^= m << ((a.bit_length() - 1) - dm)
    return a


def gf2_poly_gcd(a, b):
    while b:
        a, b = b, gf2_poly_mod(a, b)
    return a


def gf2_mod_mul(a, b, mod):
    return gf2_poly_mod(gf2_poly_mul(a, b), mod)


def gf2_mod_pow(a, e, mod):
    r = 1
    a = gf2_poly_mod(a, mod)
    while e:
        if e & 1:
            r = gf2_mod_mul(r, a, mod)
        a = gf2_mod_mul(a, a, mod)
        e >>= 1
    return r


def is_irred_gf2(f, deg):
    """Rabin's irreducibility test for a degree-deg polynomial f in F_2[z]."""
    if f.bit_length() - 1 != deg or (f & 1) == 0:
        return False
    # Check z^(2^deg) == z mod f
    x = 2
    cur = x
    for _ in range(deg):
        cur = gf2_mod_mul(cur, cur, f)
    if cur != x:
        return False
    # Check gcd(z^(2^(deg/p)) - z, f) == 1 for each prime p | deg
    for p in prime_factors_trial(deg):
        cur = x
        for _ in range(deg // p):
            cur = gf2_mod_mul(cur, cur, f)
        if gf2_poly_gcd(cur ^ x, f) != 1:
            return False
    return True


def build_singer_even(m, prim_poly):
    """
    Construct a Singer PDS of order q = 2^m directly from a primitive
    polynomial of degree 3m over F_2 via Tr_{F_{q^3}/F_q}(g^j) = 0.
    """
    q = 1 << m
    v = q * q + q + 1
    deg = 3 * m
    if not is_irred_gf2(prim_poly, deg):
        return None
    # Verify z = 2 has exact projective order v in F_{2^{3m}}^* / F_{2^m}^*
    zv = gf2_mod_pow(2, v, prim_poly)
    if gf2_mod_pow(zv, q, prim_poly) != zv:
        return None
    for p in prime_factors_trial(v):
        zd = gf2_mod_pow(2, v // p, prim_poly)
        if gf2_mod_pow(zd, q, prim_poly) == zd:
            return None
    # Compute base Singer set B0 = {j in [0, v-1] : g^j + g^{qj} + g^{q^2 j} == 0}
    B0 = []
    cur = 1
    for j in range(v):
        c1 = gf2_mod_pow(cur, q, prim_poly)
        c2 = gf2_mod_pow(c1, q, prim_poly)
        if (cur ^ c1 ^ c2) == 0:
            B0.append(j)
        cur = gf2_mod_mul(cur, 2, prim_poly)
    return B0


# ---------------------------------------------------------------------------
# Direct F_{p^3} and F_{9^3} Singer construction (for odd q in {3,5,7,9,11})
# ---------------------------------------------------------------------------

def build_singer_prime(p):
    """
    Construct a Singer PDS of odd prime order q = p by finding a primitive
    cubic polynomial over F_p and taking coordinate 2 equal to 0 (an F_p-hyperplane).
    """
    v = p * p + p + 1
    pfacs = prime_factors_trial(v)

    def mul_c(A, B, c1, c0):
        # Multiply in F_p[x]/(x^3 + c1*x + c0) -> x^3 = -c1*x - c0
        a0, a1, a2 = A
        b0, b1, b2 = B
        t0 = a0 * b0
        t1 = a0 * b1 + a1 * b0
        t2 = a0 * b2 + a1 * b1 + a2 * b0
        t3 = a1 * b2 + a2 * b1
        t4 = a2 * b2
        # Reduce t4*x^4 = t4*(-c1*x^2 - c0*x), t3*x^3 = t3*(-c1*x - c0)
        r0 = (t0 - t3 * c0) % p
        r1 = (t1 - t3 * c1 - t4 * c0) % p
        r2 = (t2 - t4 * c1) % p
        return (r0, r1, r2)

    def pow_c(A, e, c1, c0):
        r = (1, 0, 0)
        while e:
            if e & 1:
                r = mul_c(r, A, c1, c0)
            A = mul_c(A, A, c1, c0)
            e >>= 1
        return r

    for c0 in range(1, p):
        for c1 in range(p):
            # Check irreducible (no root in F_p)
            if any((x * x * x + c1 * x + c0) % p == 0 for x in range(p)):
                continue
            # Check projective order of x = (0,1,0) is v
            xv = pow_c((0, 1, 0), v, c1, c0)
            if xv[1] != 0 or xv[2] != 0:
                continue
            if any(pow_c((0, 1, 0), v // pf, c1, c0)[1:] == (0, 0) for pf in pfacs):
                continue
            B0 = []
            cur = (1, 0, 0)
            for j in range(v):
                if cur[2] == 0:
                    B0.append(j)
                cur = mul_c(cur, (0, 1, 0), c1, c0)
            return B0
    return None


def build_singer_q9():
    """
    Construct a Singer PDS of order q = 9 (v = 91) directly in F_3[x]/(f(x))
    where f(x) has degree 6 over F_3 and x has projective order 91 over F_9.
    """
    q = 9
    v = 91
    pfacs = [7, 13]

    def p3_mul(A, B, mod):
        res = [0] * (len(A) + len(B) - 1)
        for i, a in enumerate(A):
            if a:
                for j, b in enumerate(B):
                    res[i + j] = (res[i + j] + a * b) % 3
        deg = len(mod) - 1
        for i in range(len(res) - 1, deg - 1, -1):
            c = res[i]
            if c:
                for j in range(deg + 1):
                    res[i - deg + j] = (res[i - deg + j] - c * mod[j]) % 3
        return tuple(res[:deg])

    def p3_pow(A, e, mod):
        r = (1, 0, 0, 0, 0, 0)
        while e:
            if e & 1:
                r = p3_mul(r, A, mod)
            A = p3_mul(A, A, mod)
            e >>= 1
        return r

    # x^6 + x + 2 is primitive over F_3 (degree 6)
    mod = (2, 1, 0, 0, 0, 0, 1)
    x = (0, 1, 0, 0, 0, 0)
    xv = p3_pow(x, v, mod)
    if p3_pow(xv, q, mod) != xv:
        return None
    for pf in pfacs:
        xd = p3_pow(x, v // pf, mod)
        if p3_pow(xd, q, mod) == xd:
            return None
    # Trace from F_{9^3} to F_9: cur + cur^9 + cur^81 == 0
    B0 = []
    cur = (1, 0, 0, 0, 0, 0)
    for j in range(v):
        c1 = p3_pow(cur, 9, mod)
        c2 = p3_pow(c1, 9, mod)
        if all((cur[i] + c1[i] + c2[i]) % 3 == 0 for i in range(6)):
            B0.append(j)
        cur = p3_mul(cur, x, mod)
    return B0


def all_affine_copies_with_1248(B0, v):
    """
    Exhaustively enumerate ALL affine copies B = d*B0 + s (gcd(d, v) = 1,
    s in Z/vZ) containing {1, 2, 4, 8} WITHOUT assuming Baer's theorem.

    Any affine copy containing {1, 2} maps some ordered pair (b1, b2) of
    distinct elements of B0 to (1, 2), uniquely forcing:
      d = (b2 - b1)^(-1) mod v  (requires gcd(b2 - b1, v) = 1),
      s = (1 - d * b1) mod v.
    Checking all ordered pairs (b1, b2) in B0^2 is therefore 100% exhaustive.
    """
    B0_set = set(B0)
    hits = []
    seen_sets = set()
    for b1 in B0:
        for b2 in B0:
            if b1 == b2:
                continue
            diff = (b2 - b1) % v
            if math.gcd(diff, v) != 1:
                continue
            # Check if 4 and 8 land in d*B0 + s, i.e., if inv_d*(4-s) and inv_d*(8-s) are in B0
            # Since s = 1 - d*b1, inv_d*(y - s) = b1 + diff*(y - 1) mod v!
            if ((b1 + 3 * diff) % v) not in B0_set:
                continue
            if ((b1 + 7 * diff) % v) not in B0_set:
                continue
            d = pow(diff, -1, v)
            s = (1 - d * b1) % v
            B = tuple(sorted((d * x + s) % v for x in B0))
            if B not in seen_sets:
                seen_sets.add(B)
                hits.append(B)
    return hits


def main():
    t0 = time.time()
    failures = []

    def check(cond, msg):
        if not cond:
            failures.append(msg)
            print(f"[FAIL] {msg}")
        else:
            print(f"[PASS] {msg}")

    print("=== PART 1: EXHAUSTIVE AFFINE-COPY CENSUS OF SINGER PDS (ODD q <= 11, EVEN q <= 64) ===")
    # 1a. Odd prime powers q in {3, 5, 7, 9, 11}
    odd_ok = True
    for q in (3, 5, 7, 9, 11):
        v = q * q + q + 1
        B0 = build_singer_q9() if q == 9 else build_singer_prime(q)
        ok_pds, _ = is_pds(B0, v) if B0 is not None else (False, "none")
        if not ok_pds:
            odd_ok = False
            break
        hits = all_affine_copies_with_1248(B0, v)
        if hits:
            odd_ok = False
            break
    check(odd_ok, "Odd orders q in {3, 5, 7, 9, 11}: all Singer base sets verified as PDS, ZERO affine copies contain {1,2,4,8}")

    # 1b. Even prime powers q in {4, 8, 16, 32, 64} using standard primitive polynomials over F_2:
    # m=2 (deg 6):  x^6 + x + 1                                     = 0b1000011 = 67
    # m=3 (deg 9):  x^9 + x^4 + 1                                   = 0b1000010001 = 529
    # m=4 (deg 12): x^12 + x^6 + x^4 + x + 1                        = 4179
    # m=5 (deg 15): x^15 + x + 1                                    = 32771
    # m=6 (deg 18): x^18 + x^7 + 1                                  = 262273
    even_specs = [
        (2, 4, 67),
        (3, 8, 529),
        (4, 16, 4179),
        (5, 32, 32771),
        (6, 64, 262273),
    ]
    even_hits_by_q = {}
    all_even_pds_ok = True
    baer_auto_ok = True
    for m, q, poly in even_specs:
        v = q * q + q + 1
        B0 = build_singer_even(m, poly)
        ok_pds, _ = is_pds(B0, v) if B0 is not None else (False, "none")
        if not ok_pds:
            all_even_pds_ok = False
            continue
        hits = all_affine_copies_with_1248(B0, v)
        even_hits_by_q[q] = hits
        # Verify EVERY hit automatically satisfies 2B = B and 0 not in B
        for B in hits:
            Bset = set(B)
            if 0 in Bset or set((2 * x) % v for x in B) != Bset:
                baer_auto_ok = False

    check(all_even_pds_ok, "Even orders q in {4, 8, 16, 32, 64}: all 5 Singer base sets directly verified from raw PDS definition")
    check(len(even_hits_by_q[4]) == 0, "Order q = 4 (v = 21): ZERO affine copies contain {1,2,4,8}")
    check(baer_auto_ok and all(len(even_hits_by_q[q]) > 0 for q in (8, 16, 32, 64)),
          "Orders q in {8, 16, 32, 64}: affine-copy hit counts by q = "
          + str({q: len(even_hits_by_q[q]) for q in (8, 16, 32, 64)})
          + "; every hit satisfies 2B = B and 0 not in B")

    # 1c. Independently cross-check all 51 Sidon k in [13, 65] across q <= 64
    sidon_13_65 = [k for k in range(13, 66) if is_sidon({1, 2, 4, 8, k})]
    found_nonpow2 = {}
    for k in sidon_13_65:
        if (k & (k - 1)) == 0:
            continue
        qs = []
        for q in (8, 16, 32, 64):
            v = q * q + q + 1
            kr = k % v
            if kr in (1, 2, 4, 8):
                continue
            if any(kr in B for B in even_hits_by_q[q]):
                qs.append(q)
        if qs:
            found_nonpow2[k] = qs

    check(len(sidon_13_65) == 51 and found_nonpow2 == {37: [8], 55: [8, 32]},
          f"Independent census across ALL q <= 64 for 51 Sidon k in [13,65]: non-power-of-2 hits = {found_nonpow2} (k=59 absent for q<=64)")

    # 1d. Cross-check sharpness witnesses k*=7681 (Thm 1) and k=91 (Thm 2) and Family II k_3=21, k_6=1365
    hit_7681 = any((7681 % 73) in B and (7681 % 73) not in (1, 2, 4, 8) for B in even_hits_by_q[8])
    hit_91 = any((91 % 273) in B and (91 % 273) not in (1, 2, 4, 8) for B in even_hits_by_q[16])
    no_21_1365 = all(
        all((k % (q * q + q + 1)) not in B for B in even_hits_by_q[q])
        for k in (21, 1365)
        for q in (8, 16, 32, 64)
    )
    check(hit_7681 and hit_91 and no_21_1365,
          "Independent census confirms sharpness witnesses k*=7681 (q=8) and k=91 (q=16), and zero hits for k_3=21, k_6=1365")

    print("\n=== PART 2: INDEPENDENT DIRECT CERTIFICATE FOR k = 59 AT q = 512 (v = 262,657) ===")
    # Explicit degree-27 polynomial over F_2:
    # M(z) = z^27 + z^25 + z^24 + z^19 + z^15 + z^11 + z^9 + z^8 + z^3 + z + 1
    M_exps = [27, 25, 24, 19, 15, 11, 9, 8, 3, 1, 0]
    M = sum(1 << e for e in M_exps)
    q512 = 512
    v512 = q512 * q512 + q512 + 1  # 262657

    irred_M = is_irred_gf2(M, 27)
    check(irred_M, "Rabin irreducibility test: M(z) = z^27+z^25+z^24+z^19+z^15+z^11+z^9+z^8+z^3+z+1 is irreducible over F_2")

    # Verify exact projective order v512 = 262657 of z in F_{2^27}^* / F_{512}^*
    z_v = gf2_mod_pow(2, v512, M)
    in_base_field = (gf2_mod_pow(z_v, q512, M) == z_v) and (z_v != 0)
    pfacs_v512 = prime_factors_trial(v512)
    no_proper_div = all(
        gf2_mod_pow(gf2_mod_pow(2, v512 // p, M), q512, M) != gf2_mod_pow(2, v512 // p, M)
        for p in pfacs_v512
    )
    check(in_base_field and no_proper_div,
          f"Exact projective order of z in F_{{2^27}}^*/F_{{512}}^* is v = {v512} (prime factors: {pfacs_v512})")

    # Directly compute Tr_{F_{2^27}/F_{512}}(z^j) = z^j + z^{512j} + z^{512^2 j} mod M(z)
    def trace_27_to_9(j):
        a = gf2_mod_pow(2, j, M)
        a1 = gf2_mod_pow(a, q512, M)
        a2 = gf2_mod_pow(a1, q512, M)
        return a ^ a1 ^ a2

    tr_zero_ok = all(trace_27_to_9(j) == 0 for j in (1, 2, 4, 8, 59))
    tr_0_nonzero = (trace_27_to_9(0) == 1)
    check(tr_zero_ok and tr_0_nonzero and is_sidon({1, 2, 4, 8, 59}),
          "Direct Frobenius trace in F_2[z]/(M(z)): Tr(z^j) = 0 for j in {1,2,4,8,59} and Tr(1) = 1 != 0")

    print("\n=== PART 3: INDEPENDENT BRUTE-FORCE CHECK OF THEOREM 1 THRESHOLD (q <= 1000) ===")
    # Check directly that for all integers q in [8, 1000] (even), q^2+q+1 never divides 2^r - 1 for 1 <= r <= 8
    no_div_1_8 = all(
        ((1 << r) - 1) % (q * q + q + 1) != 0
        for q in range(8, 1001, 2)
        for r in range(1, 9)
    )
    first_hit_9 = ((1 << 9) - 1) % (8 * 8 + 8 + 1) == 0
    check(no_div_1_8 and first_hit_9,
          "Brute-force divisibility check (8 <= q <= 1000 even): zero divisors of 2^r-1 for r<=8; 73 | 2^9-1")

    print("\n=== PART 4: POSITIVE & NEGATIVE CONTROLS ===")
    # Positive control: B2 = {1, 2, 4} mod 7 is a valid PDS of order 2
    ok_b2, _ = is_pds([1, 2, 4], 7)
    check(ok_b2, "Positive control: {1, 2, 4} mod 7 passes raw PDS check (order q = 2)")

    # Negative control 1: non-Sidon k = 14 must be rejected by is_sidon
    check(not is_sidon({1, 2, 4, 8, 14}),
          "Negative control 1: non-Sidon {1, 2, 4, 8, 14} rejected (2 + 14 = 8 + 8 = 16)")

    # Negative control 2: in F_2[z]/(M(z)), j = 58 and j = 13 must have NONZERO trace
    tr_58 = trace_27_to_9(58)
    tr_13 = trace_27_to_9(13)
    check(tr_58 != 0 and tr_13 != 0,
          f"Negative control 2: direct Frobenius traces Tr(z^58) != 0 and Tr(z^13) != 0 in F_{{2^27}}")

    # Negative control 3: tampered polynomial M_bad = M ^ (1 << 2) must fail Rabin irreducibility or trace check
    M_bad = M ^ (1 << 2)
    bad_irred = is_irred_gf2(M_bad, 27)
    bad_tr59 = (
        gf2_mod_pow(2, 59, M_bad)
        ^ gf2_mod_pow(2, 59 * q512, M_bad)
        ^ gf2_mod_pow(2, 59 * q512 * q512, M_bad)
    )
    check((not bad_irred) or (bad_tr59 != 0),
          f"Negative control 3: tampered M(z)+z^2 rejected (irred={bad_irred}, Tr(z^59)==0 is {bad_tr59 == 0})")

    dt = time.time() - t0
    print(f"\nCompleted in {dt:.3f}s | Failures: {len(failures)}")
    if failures:
        sys.exit(1)


if __name__ == "__main__":
    main()
