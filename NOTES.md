# Research Notes and Prior-Art Log — Erdős Problem #707

## 1. Live Status and Existing Counted Partials

- `ops/mm.py 707`: `707 | open for partials | counted partials: 3 | set aside: 0`.
- `ops/status.py 707`: `status: solved | claim: disproved | updated 2026-10-08 | claims 2: 1947_12_01_hall, 2025_10_22_alexeev_mixon`.
- `problemas.json["cerrados"]`: `#707` is not in `cerrados`.
- `FormalConjectures/ErdosProblems/707.lean`: Formalizes both the general cyclic PDS version and the prime-power version (`disproved` by Hall 1947 and Alexeev–Mixon 2025).
- `erdosproblemaday.com/report/707`: `Not found`.
- All 3 existing `COUNTED.md` submissions reviewed via `ops/rev.py`:
  1. `r4lnh3` (Iban Ameztoy, 2026-12-28, VERIFIED): Cyclic plane exclusions for 4-element sets `{0, 1, 3, 1 + 2d}` when `d | q` and `gcd(d - 1, v) = 1`, plus prime divisibility exclusions for `{0, 1, 4, 11}` when `3 | q`.
  2. `6iqfuf` (David Balsa, 2026-12-26, VERIFIED): Finite census of 401 four-element Sidon sets (`d <= 20`) for orders `m <= 11`.
  3. `vkptv9` (Aleznox, 2026-12-29, VERIFIED): Finite census of 8,628 four-element Sidon sets (`d <= 50`) for orders `q <= 37` and Singer sets `q <= 127`.
- **Overlap assessment:** All three existing partials focus exclusively on **4-element** Sidon sets; none address the 5-element extensions `A_k = {1, 2, 4, 8, k}`, the sharp `|d - c| <= 8` Type I threshold, the high-NAF-weight family `k_{3s} = (4^{3s} - 1)/3`, the `F_2[u]` trace-polynomial exact criterion/degree law `P_k(u)`, norm order-pinning, or the universal Singer finiteness and exact `[13, 65]` classification.

## 2. Prior-Art Searches (Pre-Work and Pre-Ready)

- **Alexeev–Mixon (`arXiv:2510.19804`, fetched via `ops/axget.py`):** Sections 1, 3, 5, 8 read carefully. Proves `{-8, -6, 0, 1, 4}` (revisiting Hall 1947) and `{1, 2, 4, 8, 13}` do not extend to any cyclic PDS using Baer's (1946) polarity theorems (giving `2B = B` for even `q`). Does not analyze general `{1, 2, 4, 8, k}`, sharp `|d - c| <= 8` bounds, high-weight families, or the `F_2[u]` trace polynomial `P_k(u)`.
- **`ops/ghtree.py 707` and `ops/ghprior.sh 707`:** Returned `Aleznox/erdos-707`, `davidbp87-droid/erdos-707-sidon-pds-d40-q127`, `dumbjack/erdos-707-singer-construction-lean`, `zxc676767/sidon-singer-cubic-obstruction`, and `grandchallenge/MATH-PROGRAMME` (`editorial/0707.md`). Inspected `zxc676767/sidon-singer-cubic-obstruction/README.md` (covers only 4-element sets `{0,1,3,11}`, `{0,1,4,11}`, `{0,1,3,7}`, `{0,1,3,9}`) and `main` branches of related repos: zero overlap.
- **`ops/hexagrep.py 'perfect difference set'`:** 0 matches.
- **`grep` on `ops/nistal.txt`:** 0 matches for `707`, `Sidon`, or `perfect difference`.
- **DataCite (`ops/dcs.py`):** 3 queries (`"perfect difference set" "Sidon"`, `"1, 2, 4, 8" "difference set"`, `"Erdos" "707"`): 13 + 1 + 2 hits; zero overlap with `{1, 2, 4, 8, k}` or `P_k(u)`.
- **GitHub name/topic searches (`ops/ghname.sh`, `gh api search/issues`):** 8 queries covering `1,2,4,8`, `P_k(u)`, `x^3+ux+u`, `Singer`, `707`, `262657 Sidon` (0 hits), `1365 "1, 2, 4, 8"` (0 math hits), and `repo:1337isnot1337/solved-conjectures 707` (issue `#1122` is only the problem statement). DataCite `"262657" "difference set"` returned 0 hits. Zero overlap.
- **Web searches (excluding all forbidden domains):** Checked recent 2025–2026 literature on Problem #707 (Hall 1947, Alexeev–Mixon 2025, Mueller 2025, Sawin 2025, Niu 2026). None contain Theorems 1–4.

## 3. Caught Mistakes and Sharpness Discoveries During Proof Development

1. **Order `q = 4` (`v = 21`) and `q = 6` (`v = 43`) direct exclusion:** An initial draft assumed `{1, 2, 4, 8, 16}` was a valid PDS mod `21`. Checking directly caught `1 - 16 = 6 = 8 - 2 (mod 21)`, and checking `q = 6` caught `2^7 = 128 = -1 (mod 43) => 42 - 41 = 1 = 2 - 1 (mod 43)`. This eliminated `q <= 6` without invoking Tarry/Bruck–Ryser and sharpened Theorem 1's exact threshold from `|d - c| <= 5` all the way to `|d - c| <= 8`.
2. **Exact sharpness of Theorem 1 at `|d - c| = 9`:** Testing candidate Type I identities revealed that `2^9 - 1 = 511 = 7 * 73` genuinely allows embeddings at order `q = 8` (`v = 73`), giving the explicit sharpness witnesses `k = 527 = 2^9 + 2^4 - 2^0` and `k* = 7681 = 2^{13} + 2^0 - 2^9` (which satisfies the literal hypothesis `0 <= d - b <= 3` and `|d - c| = 9`).
3. **Essentiality of `3 | t` in Theorem 2:** Testing `k_t = (4^t - 1)/3` revealed that `k = 91 = 273/3` embeds in an order-16 Singer PDS mod `273` (`3 not | 91`). Adding `3 | t` (`t = 3s`) combined with `9 not | (q^2 + q + 1)` closed the proof unconditionally for all cyclic planes.
4. **Off-by-one count in `[13, 65]`:** Caught by `verify_all.py` on its first run: `{13} U {16, ..., 65}` contains `51` Sidon integers (`3` powers of `2`, `3` non-power-of-2 embeddings `{37, 55, 59}`, and `45` forbidden), not `50`.
5. **Self-contained proof of infinitude for `k = 2^r` (Theorem 4(1)):** Rather than citing an external theorem (e.g., Cohen's theorem on primitive elements of trace zero), we derived Lemma 5.2 (the elementary Cauchy–Schwarz bound `|B_1 cap d Z/vZ| <= (q+1)/d + sqrt(q)`) to prove directly that `B_1` contains a unit in `(Z/vZ)^*` for every prime `m >= 11`.

## 4. Honest Weakest Point and Open Questions

- **Scope boundary:** Theorems 1 and 2 hold for **all** cyclic projective planes (Desarguesian or not), whereas Theorems 3 and 4 rely on the Singer trace representation and therefore apply specifically to **Singer (Desarguesian)** perfect difference sets. Extending Theorem 4's finiteness for non-power-of-2 `k` to hypothetical non-Desarguesian cyclic projective planes remains open.
- **Computational part of Theorem 4(2)–(3):** While Theorem 4(1) (`q <= 2^{floor((t-3)/6)}`) and the `t <= 19` cases of Theorem 4(2) are proved completely by hand, the exact `F_2[u]` factorizations for `t in [21, 65]` (and `t = 121`) rely on the deterministic finite-field arithmetic in `verify_all.py`, cross-checked independently by brute-force affine-copy enumeration (`q <= 64`) and a direct `F_{2^27}` certificate for `k = 59` (`q = 512`) in `verify_independent.py`.
