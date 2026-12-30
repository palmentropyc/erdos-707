# Erdős Problem #707 — Five-Element Extensions `{1, 2, 4, 8, k}` in Perfect Difference Sets

Note: The printed Erdős Problem #707 was already disproved by Hall (1947) and Alexeev–Mixon (2025). This repository contains new all-order structural obstructions, an exact `F_2[u]` trace-polynomial finiteness theorem, and a complete Singer classification for `A_k = {1, 2, 4, 8, k}` (`13 <= k <= 65`).

## Contents
- `PROOF.md`: Complete, self-contained hand proofs of Theorems 1–4 and Lemmas 1.1–1.2, 5.1–5.2.
- `body.md`: Concise summary of statement, known results, theorems, method, and limits.
- `verify_all.py`: Exact algebraic and `F_2[u]` factorization verification (stdlib only, no `assert`).
- `verify_independent.py`: Independent brute-force Singer affine-copy census (`q <= 64`) and direct `F_{2^27}` Frobenius-trace certificate for `k = 59, q = 512` (stdlib only, no `assert`).
- `run_all.sh`: Reproduces both verification scripts into `logs/` in under 1 second.
- `NOTES.md`: Prior-art search log, sharpness discoveries, and honest assessment of limits.

## Reproduce
```sh
sh run_all.sh
```

## Use of AI
This repository (proofs, exposition, and Python verification scripts) was written by Google Gemini in Antigravity at Daniel Seijo's request, verified computationally with two independent pure-Python scripts, and has not been reviewed by a human mathematician.
