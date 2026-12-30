# Odd-Alphabet Disproof of the Rich-Word Repetition Threshold Conjecture ($d = 2r + 1 \ge 5$)

## 1. Original Conjecture and Literature Context
An infinite word $\mathbf{w}$ over a $d$-letter alphabet is **rich** (in palindromes) if every finite factor of length $m$ contains the maximum possible $m + 1$ distinct palindromic factors (including the empty word). The **critical exponent** $\mathrm{ce}(\mathbf{w})$ is the supremum of $|u|/t$ over all finite factors $u$ of $\mathbf{w}$ with period $t \ge 1$, and the **repetition threshold** of $d$-ary rich words is $\mathrm{RT}(\mathcal{C}_d) = \inf\{\mathrm{ce}(\mathbf{w}) : \mathbf{w} \in \mathcal{C}_d\}$.

Dvořáková and Pelantová (*Electron. J. Combin.* **33**(2) 2026, #P2.15, `doi:10.37236/14600`, `arXiv:2509.06104`, Conjecture 3; restated as Conjecture 1.1 in Dvořáková, Mol, and Pelantová, `arXiv:2611.13676`, 2026-11-10) conjectured that $\mathrm{RT}(\mathcal{C}_d) = E^*(\mathbf{u}_{2d-1})$ for all $d \ge 2$, where $E^*(\mathbf{u}_{2d-1})$ is the asymptotic critical exponent of a canonical $2d-1$ letter fixed point. For odd $d = 2r + 1$ ($2d - 1 = 4r + 1$), Property 7 of Dvořáková–Pelantová (`arXiv:2509.06104` / `doi:10.37236/14600`) gives:
$$E^*(\mathbf{u}_{4r+1}) = 1 + \frac{1}{3 - \lambda_r},$$
where $\lambda_r > 2$ is the unique real root of $x^{2r+1} - 2x^{2r} - 1 = 0$. Equality holds for $d = 2, 3, 4$.

## 2. Exact Contribution and Delta over $d = 5$ Prior Art
- **Prior $d = 5$ results (credited explicitly):** Qianghao Wu (`2026-11-27`, `doi:10.5281/zenodo.24580785`) proved $\mathrm{RT}(\mathcal{C}_5) \le E^*(\mathbf{u}_9)$; Tomás Correia (`2026-12-08`, `doi:10.5281/zenodo.24967752`) gave the **first disproof for $d = 5$** via a computer-assisted morphic image of $\mathbf{u}_{10}$ with $\mathrm{ce} = 35/17 < E^*(\mathbf{u}_9)$; `@chelindos-eng` (`2026-12-25`, `lefttosolve.com/p/rich-words-threshold-five`, `lefttosolve2/open-math-agents` PR #367316) gave the **first Lean 4 formalization for $d = 5$**.
- **Our contribution:** An **elementary, uniform inductive construction and pure-kernel Lean 4 proof for ALL odd alphabets $d = 2r + 1 \ge 5$ simultaneously** — giving the **first counterexamples and disproofs for every odd $d = 7, 9, 11, \dots$** (no prior art found for $d \ge 7$ or any infinite odd family as of `2026-12-30`). No priority is claimed for $d = 5$.

## 3. Main Theorem and Numerical Examples
For every integer $r \ge 2$ ($d = 2r + 1$), `RichWordsOddDisproof.rich_words_odd_disproof` constructs an explicit surjective infinite $(2r+1)$-ary rich word $\mathbf{w}_{2r+1}$ with **exact critical exponent**:
$$\mathrm{RT}(\mathcal{C}_{2r+1}) \;\le\; \mathrm{ce}(\mathbf{w}_{2r+1}) \;=\; \frac{2|R_r| + 3}{|R_r| + 1} \;=\; 2 + \frac{6}{7 \cdot 4^r - 10} \;<\; 1 + \frac{1}{3 - \lambda_r} \;=\; E^*(\mathbf{u}_{4r+1}).$$

| $r$ | $d = 2r+1$ | $|R_r|$ | Exact $\mathrm{ce}(\mathbf{w}_d)$ | Decimal | Conjectured $E^*(\mathbf{u}_{4r+1})$ | Status |
|---:|---:|---:|---:|---:|---:|---|
| $2$ | $5$ | $16$ | $35/17$ | $2.05882353$ | $2.05928545$ | Independent uniform instance (first $d=5$: Correia; Lean: `@chelindos-eng`) |
| $3$ | $7$ | $72$ | $147/73$ | $2.01369863$ | $2.01516919$ | **First disproof for $d = 7$** |
| $4$ | $9$ | $296$ | $595/297$ | $2.00336700$ | $2.00386152$ | **First disproof for $d = 9$** |
| $5$ | $11$ | $1192$ | $2387/1193$ | $2.00083822$ | $2.00097278$ | **First disproof for $d = 11$** |

## 4. Key Proof Idea
1. **Inductive $2^+$-free rich seeds (`BaseWords.lean`):** Define $B_2 = \mathtt{12122121}$, $A_r = B_{r-1}\,r\,B_{r-1}$, $B_r = A_r\,r\,r\,A_r$ ($r \ge 3$), and $R_r = B_r B_r$ over $\{1,\dots,r\}$. Then $|R_r| = (7\cdot 4^r - 16)/6$, $R_r$ is rich and $2^+$-free (overlap-free), and $R_r$ has exactly $2r$ nonempty palindromic prefixes $P_0 \subsetneq \dots \subsetneq P_{2r-1} = R_r$.
2. **$\tau$-twisted primitive morphism & $\mathtt{00}$-delimited coding (`SigmaMorph.lean`, `BlockInvariants.lean`):** Append $P_{2r} := R_r\mathtt{0}R_r$ and $D_r := P_{2r}\mathtt{00}P_{2r}$, let $\tau$ fix $\mathtt{0}$ and swap $i \leftrightarrow i + r$ ($1 \le i \le r$), and code the fixed point $\sigma_{2r+1}^\omega(A)$ via $\pi_d(A) = \mathtt{00}D_r$, $\pi_d(B) = \mathtt{00}\tau(D_r)$, $\pi_d(\alpha_j) = \mathtt{00}P_j$, $\pi_d(\beta_j) = \mathtt{00}\tau(P_j)$.
3. **Richness via palindromic closure (`Richness.lean`):** Prove `IsRich (F r n)` for every level $n$ using Droubay–Justin–Pirillo's palindromic-closure theorem, yielding `IsInfRich (w_odd r)`.
4. **Exact critical exponent (`SquareDescent.lean`, `ExponentUpper.lean`, `Main.lean`):** Combine $\mathtt{00}$-block synchronization, orbit-free symbolic square descent in $\sigma_{2r+1}^T(A)$, and wing-mismatch bounds to prove `AvoidsExpGt`, paired with the explicit index-$1$ factor $\mathtt{0}R_r\mathtt{0}R_r\mathtt{0}$ of length $2|R_r|+3$ and period $|R_r|+1$.
5. **Algebraic separation (`ExactBound.lean`):** Prove uniqueness of $\lambda_r > 2$ and evaluate $f_r(x_r) < 0$ at $x_r = 2 + 6/(7\cdot 4^r - 4)$ via a Bernoulli reciprocal bound, yielding $2 + 6/(7\cdot 4^r - 10) < 1 + 1/(3 - \lambda_r)$.

## 5. Most Easily Misunderstood Boundaries (Audit Notes)
- **Upper bound on $\mathrm{RT}$, NOT exact value of $\mathrm{RT}$:** We prove $\mathrm{ce}(\mathbf{w}_{2r+1}) = 2 + 6/(7\cdot 4^r - 10)$ exactly, which implies $\mathrm{RT}(\mathcal{C}_{2r+1}) \le 2 + 6/(7\cdot 4^r - 10) < E^*(\mathbf{u}_{4r+1})$. Determining the **exact** repetition threshold $\mathrm{RT}(\mathcal{C}_{2r+1})$ remains open!
- **Unique algebraic root $\lambda_r$ vs $\mathrm{RT}(\mathcal{C}_{2r+1})$:** The Lean clause `∃! lam : ℝ, 2 < lam ∧ charPoly r lam = 0` ensures non-vacuity of the conjectured benchmark $1 + 1/(3 - \lambda_r)$; it does not characterize $\mathrm{RT}(\mathcal{C}_{2r+1})$.
- **External citation bridge (`Property 7`):** Lean verifies $\mathrm{ce}(\mathbf{w}_{2r+1}) < 1 + 1/(3 - \lambda_r)$ directly against the root $\lambda_r$ of $x^{2r+1} - 2x^{2r} - 1 = 0$. The equality $E^*(\mathbf{u}_{4r+1}) = 1 + 1/(3 - \lambda_r)$ is an **external mathematical dependency** cited from Dvořáková–Pelantová (`arXiv:2509.06104` Property 7 / `doi:10.37236/14600`) and is **not** re-proved inside Lean.
- **$\mathrm{ce}$ vs $E^*$ and even alphabets:** We formalize exact $\mathrm{ce}(\mathbf{w}_{2r+1})$, not $E^*(\mathbf{w}_{2r+1})$ (removed in `v2.0.0`). Even alphabets $d = 2r \ge 6$ are not disproved and remain open.

## 6. Verification Entry & Archival Identifiers
- **Trusted Challenge statement:** `lean/Challenge.lean` (89 lines, Mathlib-only imports); proved by `lean/Solution.lean` (`0 sorry`, `0 native_decide`, axioms `[propext, Classical.choice, Quot.sound]`, verified by `lake comparator` with Lean kernel + `nanoda_bin` + `con-ron`).
- **Independent cross-checks:** `scripts/verify.py` (6 deterministic suites + `v1.0.0` draft-bug regression) and `scripts/verify_infinite_odd_disproof.cpp` ($d = 5, 7, 9, 11$ up to $19.6\text{M}$ letters).
- **Archival DOIs:** Zenodo Version DOI [`10.5281/zenodo.25777528`](https://doi.org/10.5281/zenodo.25777528) (`v2.0.2`); Concept DOI [`10.5281/zenodo.25777464`](https://doi.org/10.5281/zenodo.25777464).
