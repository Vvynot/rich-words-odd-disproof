# Disproof of the Rich-Word Repetition Threshold Conjecture for All Odd Alphabets $d = 2r + 1 \ge 5$ (Lean 4 Formal Proof)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25777464.svg)](https://doi.org/10.5281/zenodo.25777464)

This repository contains a **pure-kernel Lean 4 formal proof** (modularized under `lean/MathProof/RichWords/*.lean` with a concise, Mathlib-only 89-line trusted statement in [`lean/Challenge.lean`](lean/Challenge.lean) and proved entry point [`lean/Solution.lean`](lean/Solution.lean); `0 sorry`, `0 native_decide`, strictly `[propext, Classical.choice, Quot.sound]`) constructing, for **every odd alphabet size $d = 2r + 1 \ge 5$**, a surjective infinite $d$-rich word $\mathbf{w}_{2r+1}$ with exact critical exponent $2 + \frac{6}{7 \cdot 4^r - 10}$ strictly below $1 + \frac{1}{3 - \lambda_r}$, where $\lambda_r > 2$ is the unique real root of $x^{2r+1} - 2x^{2r} - 1 = 0$. Combined with the externally cited **Property 7** of Dvořáková & Pelantová (*EJC* 33(2) 2026 #P2.15, `doi:10.37236/14600`, `arXiv:2509.06104`, identifying $E^*(\mathbf{u}_{4r+1}) = 1 + \frac{1}{3 - \lambda_r}$, not re-proved inside Lean), this disproves Conjecture 3 (restated as Conjecture 1.1 in Dvořáková, Mol, and Pelantová, `arXiv:2611.13676`) for every odd $d = 2r + 1 \ge 5$.

> **Audit & Scope Note:** Inside Lean 4, `RichWordsOddDisproof.rich_words_odd_disproof` proves exact $\mathrm{ce}(\mathbf{w}_{2r+1}) = 2 + \frac{6}{7 \cdot 4^r - 10} < 1 + \frac{1}{3 - \lambda_r}$, where $\lambda_r > 2$ is the unique real root of $x^{2r+1} - 2x^{2r} - 1 = 0$. This gives a strict **upper bound** on $\mathrm{RT}(\mathcal{C}_{2r+1})$ (the exact repetition threshold $\mathrm{RT}(\mathcal{C}_{2r+1})$ remains open). The identification $E^*(\mathbf{u}_{4r+1}) = 1 + \frac{1}{3 - \lambda_r}$ is an **external mathematical citation** from Dvořáková & Pelantová (`arXiv:2509.06104`, Property 7 / `doi:10.37236/14600`) and is not re-proved inside Lean.

## Important Corrections from `v1.0.0` (See [`CHANGELOG.md`](CHANGELOG.md))
1. **Corrected fatal coding typo in `v1.0.0`'s `paper/main.tex` line 37:** `v1.0.0`'s LaTeX draft erroneously wrote $\pi_d(A) = \mathtt{00}B_r$ and omitted $P_{2r} = R_r\mathtt{0}R_r$ and $D_r = P_{2r}\mathtt{00}P_{2r}$. Under that buggy draft coding, the factor $(c\,\mathtt{00}\,B_r\,\mathtt{00})^2 c$ ($c = r+1$; at $d=5$, length $27$, period $13$, exponent $27/13 > 35/17$) violates the bound for every $r \ge 2$. The Lean 4 proof already used the **correct** coding $\pi_d(A) = \mathtt{00}D_r$, $\pi_d(B) = \mathtt{00}\tau(D_r)$, $\pi_d(\alpha_j) = \mathtt{00}P_j$, $\pi_d(\beta_j) = \mathtt{00}\tau(P_j)$ ($0 \le j \le 2r$). All documentation, scripts, and Lean code are now 100% unified on this exact coding, and `scripts/verify.py` includes an explicit regression check confirming the old draft bug.
2. **Formalized exact lower bound & surjectivity in Lean 4:** `v2.0.0` adds `w_odd_attainsExp` (proving the exact factor $\mathtt{0}R_r\mathtt{0}R_r\mathtt{0}$ occurs at index $i = 1$ with length $2|R_r|+3$ and period $|R_r|+1$), `w_odd_surj` (full alphabet coverage), and explicit `∃! lam` non-vacuity inside `rich_words_odd_disproof`, so exact equality $\mathrm{ce}(\mathbf{w}_{2r+1}) = 2 + \frac{6}{7\cdot 4^r - 10}$ is now fully Lean-verified.
3. **Removed unproved $E^*(\mathbf{w}_d) = E^*(\mathbf{u}_{2d+1})$ claim:** Distinguished clearly between critical exponent ($\mathrm{ce}$), asymptotic critical exponent ($E^*$), and repetition threshold ($\mathrm{RT}$), and removed the unformalized $E^*(\mathbf{w}_d) = E^*(\mathbf{u}_{2d+1})$ claim from all theorem statements and verification scripts.
4. **Full $d = 5$ prior-art credit:** Explicitly credited Tomás Correia (2026-12-08, Zenodo `10.5281/zenodo.24967752`, earliest identified disproof for $d=5$ at $35/17$), `@chelindos-eng` (2026-12-25, `lefttosolve.com/p/rich-words-threshold-five`, earliest identified Lean 4 formalization of Correia's $d=5$ disproof), and Qianghao Wu (2026-11-27, Zenodo `10.5281/zenodo.24580785`). Our primary contribution is the **unified inductive construction and infinite family for ALL odd $d = 2r + 1 \ge 5$** (no earlier disproof for odd $d \ge 7$ or uniform odd family was found in the channels searched through `2026-12-30 UTC`; see [`PRIOR_ART.md`](PRIOR_ART.md)).

## Exact Construction (Authoritative Definition)
For every $r \ge 2$ ($d = 2r + 1$, $k = 2r + 1$):
- Inductively define rich palindromes over $\{1, \dots, r\}$: $B_2 = \mathtt{12122121}$, $A_r = B_{r-1}\,r\,B_{r-1}$, $B_r = A_r\,r\,r\,A_r$ ($r \ge 3$), and $R_r = B_r B_r$ ($|R_r| = (7\cdot 4^r - 16)/6$).
- Let $P_0 \subsetneq P_1 \subsetneq \dots \subsetneq P_{2r-1} = R_r$ be the $2r$ nonempty palindromic prefixes of $R_r$, and define:
  $$P_{2r} := R_r\,\mathtt{0}\,R_r, \qquad D_r := P_{2r}\,\mathtt{00}\,P_{2r}.$$
- Let $\tau$ fix $\mathtt{0}$ and swap $i \leftrightarrow i + r$ ($1 \le i \le r$). On $\mathcal{A}_k = \{A, \beta_0, \dots, \beta_{2r}, B, \alpha_0, \dots, \alpha_{2r}\}$, let $\sigma_k(A) = A\beta_0 A$, $\sigma_k(\beta_j) = \beta_{j+1}$ ($j < 2r$), $\sigma_k(\beta_{2r}) = B$, $\sigma_k(B) = B\alpha_0 B$, $\sigma_k(\alpha_j) = \alpha_{j+1}$ ($j < 2r$), $\sigma_k(\alpha_{2r}) = A$, and define $\pi_d : \mathcal{A}_k^* \to \{0, \dots, 2r\}^*$ by:
  $$\pi_d(A) = \mathtt{00}\,D_r, \qquad \pi_d(B) = \mathtt{00}\,\tau(D_r), \qquad \pi_d(\alpha_j) = \mathtt{00}\,P_j, \qquad \pi_d(\beta_j) = \mathtt{00}\,\tau(P_j) \quad (0 \le j \le 2r).$$
- Set $\mathbf{w}_{2r+1} := \pi_d(\sigma_k^\omega(A))$. Inside Lean 4, the compared theorem `RichWordsOddDisproof.rich_words_odd_disproof` formally proves the existence of a surjective infinite $(2r+1)$-rich word $w$, attainment index $i$, and positive integers $p, q$ with exact critical exponent $\frac{p}{q} = 2 + \frac{6}{7 \cdot 4^r - 10} < 1 + \frac{1}{3 - \lambda_r}$ for the unique real root $\lambda_r > 2$ of $x^{2r+1} - 2x^{2r} - 1 = 0$ (and `Solution`/`MathProof` instantiates this with $w = \mathbf{w}_{2r+1}$, $i = 1$, $p = 2|R_r|+3$, $q = |R_r|+1$). Combining this Lean-verified strict inequality with the externally cited identification $E^*(\mathbf{u}_{4r+1}) = 1 + \frac{1}{3 - \lambda_r}$ (Dvořáková & Pelantová, `doi:10.37236/14600`, Property 7; not re-proved in Lean) yields the conjecture disproof:
  $$\mathrm{RT}(\mathcal{C}_{2r+1}) \;\le\; \mathrm{ce}(\mathbf{w}_{2r+1}) \;=\; \frac{2|R_r| + 3}{|R_r| + 1} \;=\; 2 + \frac{6}{7 \cdot 4^r - 10} \;<\; 1 + \frac{1}{3 - \lambda_r} \;=\; E^*(\mathbf{u}_{4r+1}).$$

## Key Documents
- [`docs/THEOREM_EXPLAINER_EN.md`](docs/THEOREM_EXPLAINER_EN.md) — 1-screen English explainer of the theorem, numerical examples, proof mechanism, and trust boundaries.
- [`lean/Challenge.lean`](lean/Challenge.lean) & [`lean/Solution.lean`](lean/Solution.lean) — Palomar Challenge/Solution pair (`lean/comparator.json`, `lean/formalization.yaml`).
- [`RESULTS.md`](RESULTS.md) — Exact theorem statements, CE vs $E^*$ vs RT definitions, Lean scope, and limitations.
- [`PRIOR_ART.md`](PRIOR_ART.md) — Complete prior-art timeline and A–F originality classification.
- [`VERIFICATION.md`](VERIFICATION.md) — Clean-room Lean 4 verification results and `#print axioms`.
- [`REPRODUCIBILITY.md`](REPRODUCIBILITY.md) — Clean-room reproduction commands.
- [`CHANGELOG.md`](CHANGELOG.md) — Full version history and v1.0.0 errata.
- [`AUTHORS.md`](AUTHORS.md) — Authorship and AI-assistance disclosure.
- [`SHA256SUMS`](SHA256SUMS) — Cryptographic digests of all files.

## Quick Verification
```bash
cd lean && lake exe cache get && lake build MathProof Challenge Solution
cd ../scripts && python3 verify.py
```
