**Status note:** The printed Erdős Problem #707 was **already disproved** by Hall (1947, via `{-8, -6, 0, 1, 4}`) and Alexeev–Mixon (2025, `arXiv:2510.19804`, via `{1, 2, 4, 8, 13}`, Lean-verified). This partial result does not re-solve the printed question; it proves new, self-contained, all-order structural, finiteness, and classification theorems for the family `A_k = {1, 2, 4, 8, k}` across all cyclic projective planes and all Singer perfect difference sets.

## Statement

Erdős Problem #707 asks whether every finite Sidon set `A ⊂ N` embeds injectively modulo `v = q^2 + q + 1` into a cyclic perfect difference set (PDS) `B ⊂ Z/vZ` of some order `q` (or prime-power order `q`). We study the five-element Sidon extensions `A_k = {1, 2, 4, 8, k}` (Sidon iff `k = 13` or `k >= 16`) across all cyclic PDSs and all Singer PDSs.

## Known

- Hall (1947, Theorem 4.3) excluded `{-8, -6, 0, 1, 4}` from all cyclic PDSs.
- Alexeev–Mixon (2025, `arXiv:2510.19804`) used Baer's (1946) polarity theorems to show any cyclic PDS `B` containing `{1, 2, 4, 8}` has even order `q` and satisfies `2B = B`, excluding `A_13` via `16 - 13 = 4 - 1`.
- Existing counted partials on #707 (`r4lnh3`, `6iqfuf`, `vkptv9`) treat only **4-element** Sidon sets (finite censuses up to `d <= 50, q <= 127` and divisibility rules for `{0,1,3,1+2d}` and `{0,1,4,11}`).

## Result

In `PROOF.md` we prove four self-contained theorems (Theorems 1–4):

1. **Sharp Baer 2-Orbit Dichotomy & Exact `|d - c| <= 8` Threshold (all cyclic planes, Theorem 1):** Directly from `2B = B`, we exclude `q = 2, 4, 6` (without Bruck–Ryser), forcing even `q >= 8` (`v >= 73`) and `0 not in B`. For any identity `2^b k = 2^a + 2^d - 2^c` (`c not in {a, d}`), any cyclic PDS embedding forces `v | (2^|d-c| - 1)` and `2^b k = 2^a (mod v)`, or symmetrically with `a, d` swapped. Whenever `0 <= d - b <= 3` and `1 <= |d - c| <= 8`, neither branch holds, so `A_k` embeds in **no** cyclic PDS of **any** order `q` (Desarguesian or not), recovering `k = 13` and yielding infinitely many non-affine forbidden sets (`k = 2^a - (2^r - 1)` for `1 <= r <= 8`, and `k = 2^a + (2^r - 1)` for `1 <= r <= 3`). The threshold `8` is **sharp**: at `|d - c| = 9` (`2^9 - 1 = 7 * 73`), `k* = 2^13 + 2^0 - 2^9 = 7681` embeds injectively in the order-8 cyclic PDS `B_8 mod 73`.
2. **Arbitrarily High Binary & NAF Weight Forbidden Family (all cyclic planes, Theorem 2):** For every `s >= 1`, `k_{3s} = (4^{3s} - 1)/3 = sum_{j=0}^{3s-1} 4^j` (`21, 1365, 87381, ...`) has binary weight and signed-binary (NAF) weight both equal to `3s -> infinity`, yet `A_{k_{3s}}` embeds in **no** cyclic PDS of **any** order `q` (using `9 not | (q^2 + q + 1)` and `3 | k_{3s}` to force `0 in B`). The divisibility `3 | k` is essential to rule out `4k = k (mod v)`: `k = 91 = 273/3` embeds in an order-16 Singer PDS mod `273`.
3. **Exact `F_2[u]` Trace-Polynomial Criterion & Degree Law (all Singer planes, Theorem 3):** Define `P_0 = 1, P_1 = P_2 = 0, P_{k+3}(u) = u(P_{k+1}(u) + P_k(u))` in `F_2[u]`. A Sidon set `A_k` embeds in a Singer PDS of prime-power order `q` **iff** `q = 2^m` (`m >= 3`) and there exists `u in F_{2^m} \ {0, 1}` with `X^3 + uX + u` irreducible over `F_{2^m}`, root `x` of projective order `v = 4^m + 2^m + 1`, `k not in {1, 2, 4, 8} (mod v)`, and `P_k(u) = 0`. By strong induction: `P_{2j} = P_j^2`, `P_k = 0` iff `k = 2^r`, and for `k = 2^a t` (`t >= 3` odd), `deg P_k = 2^a (t - 1)/2` and `deg(P_tilde_t) <= floor((t - 3)/6)` where `P_tilde_t = P_t / u^{v_u(P_t)}`.
4. **Order-Pinning, Universal Finiteness, Sharp Bound & Complete `[13, 65]` Classification (Theorem 4):** Any valid `u in F_{2^m}` satisfies `[F_2(u) : F_2] = m` (norm-pinning). Thus:
   - `A_k` embeds in **infinitely many** Singer orders iff `k = 2^r` (`r >= 4`, proved elementarily via a Cauchy–Schwarz residue bound for all primes `m >= 11`);
   - for every non-power-of-2 `k = 2^a t` (`t >= 3` odd), `A_k` embeds in **at most finitely many** Singer sets across all prime powers `q`, always with `q = 2^m <= 2^{floor((t - 3)/6)}`;
   - for all 17 odd parts `t in {3, 5, 7, 9, 11, 13, 15, 17, 19, 23, 25, 29, 31, 49, 57, 61, 121}` and all `a >= 0`, `A_{2^a t}` embeds in **no** Singer set;
   - across **all** prime powers `q < infinity`, among the 51 Sidon integers `k in [13, 65]`: `k in {16, 32, 64}` embed infinitely often; `k = 37` embeds **uniquely** at `q = 8` (`v = 73`, smallest non-power-of-2 embedding); `k = 55` embeds **precisely** at `q in {8, 32}`; `k = 59` embeds **uniquely** at `q = 512` (`v = 262,657`, prime, **achieving exact sharpness** in `q <= 2^{floor((t-3)/6)}`); and all other **45** embed at **zero** Singer orders.

## Method

Theorems 1–3 and 4(1) are proved entirely by hand (Baer polarity, PDS uniqueness, `9 not | v`, trace rescaling `x = (a/b)g`, strong induction, field-norm pinning, and Cauchy–Schwarz). Theorem 4(2)–(3) pairs Theorem 4(1) with exact `F_2[u]` factorization (`verify_all.py`) and an independent brute-force Singer affine-copy census (`q <= 64`) plus direct `F_{2^27}` Frobenius-trace certificate for `k = 59, q = 512` (`verify_independent.py`).

## How to check

Run `sh run_all.sh` (pure Python 3 stdlib, `< 0.2 s`, zero `assert`, positive and negative controls in both scripts).

## What is not ours

The disproof of printed #707 is due to Hall (1947) and Alexeev–Mixon (2025); Baer's (1946) polarity theorems and Singer's (1938) sets are classical. Theorems 1–4, Lemmas 5.1–5.2, and the scripts are ours (written by Google Gemini in Antigravity at Daniel Seijo's request; not reviewed by a human mathematician).

## Status

Partial structural, finiteness, and exact classification results for the already-disproved Erdős Problem #707. Theorems 3–4 apply to Singer (Desarguesian) PDSs; extending finiteness for non-power-of-2 `k` to hypothetical non-Desarguesian cyclic planes remains open.
