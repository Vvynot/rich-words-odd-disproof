# Mathematical Results Statement

## Problem and Terminology
Let $\Sigma_d = \{0, 1, \dots, d-1\}$ and let $\mathcal{C}_d$ be the set of infinite **rich words** over $\Sigma_d$ (infinite words in which every factor of length $m$ contains the maximum $m+1$ distinct palindromic factors, including the empty word).
- **Critical exponent ($\mathrm{ce}(\mathbf{w})$):** $\sup \{|u|/t : u \text{ is a factor of } \mathbf{w} \text{ with period } t \ge 1\}$.
- **Asymptotic critical exponent ($E^*(\mathbf{w})$):** $\lim_{N \to \infty} \sup \{|u|/t : u \text{ factor of } \mathbf{w},\; t \ge N\}$ (clearly $E^*(\mathbf{w}) \le \mathrm{ce}(\mathbf{w})$).
- **Repetition threshold ($\mathrm{RT}(\mathcal{C}_d)$):** $\inf \{\mathrm{ce}(\mathbf{w}) : \mathbf{w} \in \mathcal{C}_d\}$.

Let $\mathbf{u}_m$ denote the fixed point of $\varphi_m(i) = \mathtt{0}(i+1)$ ($0 \le i \le m-2$), $\varphi_m(m-1) = \mathtt{0}(m-1)(m-1)$. By Dvořáková & Pelantová (`arXiv:2509.06104`, Property 7), for odd $m = 4r + 1 = 2d - 1$ ($d = 2r + 1$), $E^*(\mathbf{u}_{2d-1}) = 1 + \frac{1}{3 - \lambda}$, where $\lambda > 2$ is the unique real root of $x^{2r+1} - 2x^{2r} - 1 = 0$.

Dvořáková & Pelantová (*Electron. J. Combin.* **33**(2) 2026, #P2.15, Conjecture 3; restated as Conjecture 1.1 in Dvořáková, Mol, & Pelantová, `arXiv:2611.13676`, Nov 10, 2026) conjectured:
$$\mathrm{RT}(\mathcal{C}_d) = E^*(\mathbf{u}_{2d-1}) \qquad \text{for all } d \ge 2.$$

## Previous State of Knowledge
- Known equalities: $d = 2$ (Currie–Mol–Rampersad 2020), $d = 3$ (Currie–Mol–Peltomäki 2024), $d = 4$ (Dvořáková–Mol–Pelantová, `arXiv:2611.13676`, Nov 10, 2026).
- $d = 5$ upper bound matching conjecture: Qianghao Wu (`doi:10.5281/zenodo.24580785`, Nov 27, 2026, $\mathrm{RT}(\mathcal{C}_5) \le E^*(\mathbf{u}_9)$).
- **$d = 5$ first disproof:** Tomás Correia (*A computer-assisted construction of a five-letter rich word with critical exponent 35/17*, `doi:10.5281/zenodo.24967752`, Dec 8, 2026) constructed a 5-letter morphic image of $\mathbf{u}_{10}$ with $\mathrm{ce} = 35/17 < E^*(\mathbf{u}_9)$; first formalized in Lean 4 by `@chelindos-eng` (`lefttosolve.com/p/rich-words-threshold-five`, `lefttosolve2/open-math-agents` PR #367316, Dec 25, 2026).
- **$d \ge 6$:** No counterexamples or infinite disproof families were found across any searched channel (see [`PRIOR_ART.md`](PRIOR_ART.md)).

## Exact Theorem (100% Formally Verified in `lean/Challenge.lean` & `lean/Solution.lean` / `lean/MathProof/RichWords/*.lean`)
**Theorem (`RichWordsOddDisproof.rich_words_odd_disproof`):** For every integer $r \ge 2$ (odd alphabet size $d = 2r + 1 \ge 5$), there exist an infinite word $w : \mathbb{N} \to \mathbb{N}$ (`w = w_odd r`) and positive integers $p = 2|R_r| + 3$, $q = |R_r| + 1$ such that:
1. **Alphabet & surjectivity:** $\forall i,\, w(i) < 2r + 1$, and $\forall c < 2r + 1,\, \exists i,\, w(i) = c$ (`w_odd_lt`, `w_odd_surj`).
2. **Infinite richness:** Every finite factor of $w$ is rich (`IsInfRich w`, `w_odd_isInfRich`).
3. **Exact critical exponent upper bound:** Every periodic factor of $w$ of length $m$ and period $t > 0$ satisfies $q \cdot m \le p \cdot t$ (`AvoidsExpGt w p q`, `w_odd_avoidsExpGt`).
4. **Exact critical exponent lower bound attainment:** At index $i = 1$, the factor $\mathtt{0}R_r\mathtt{0}R_r\mathtt{0}$ occurs with exact length $m = p = 2|R_r| + 3$ and period $t = q = |R_r| + 1$ (`w_odd_attainsExp`, `factor_w_odd_one_eq`). Hence $\mathrm{ce}(w) = p/q$ exactly.
5. **Unique root & strict disproof of Conjecture 1.1:** There exists a unique real $\lambda > 2$ with $\lambda^{2r+1} - 2\lambda^{2r} - 1 = 0$ (`existsUnique_lambda`), and
   $$\mathrm{RT}(\mathcal{C}_{2r+1}) \;\le\; \mathrm{ce}(w) \;=\; \frac{p}{q} \;=\; 2 + \frac{6}{7 \cdot 4^r - 10} \;<\; 1 + \frac{1}{3 - \lambda} \;=\; E^*(\mathbf{u}_{4r+1}).$$
   *(Audit note: Lean proves the unique root $\lambda > 2$ and $\frac{p}{q} < 1 + \frac{1}{3 - \lambda}$ directly; the identification $E^*(\mathbf{u}_{4r+1}) = 1 + \frac{1}{3 - \lambda}$ is an external mathematical citation from Dvořáková & Pelantová, `arXiv:2509.06104` Property 7 / `doi:10.37236/14600`, not re-proved in Lean. Moreover, $\mathrm{ce}(w) = 2 + \frac{6}{7 \cdot 4^r - 10}$ establishes an **upper bound** on $\mathrm{RT}(\mathcal{C}_{2r+1})$; the exact value of $\mathrm{RT}(\mathcal{C}_{2r+1})$ remains open.)*

| $r$ | $d = 2r+1$ | Exact $\mathrm{ce}(\mathbf{w}_d)$ | Decimal | Conjectured $E^*(\mathbf{u}_{2d-1})$ | Novelty Status |
|---:|---:|---:|---:|---:|---|
| $2$ | $5$ | $35 / 17$ | $2.05882353$ | $2.05928545$ | Independent elementary construction (first disproof & Lean proof for $d=5$ belong to Correia 2026-12-08 & `@chelindos-eng` 2026-12-25) |
| $3$ | $7$ | $147 / 73$ | $2.01369863$ | $2.01516919$ | **Original (no prior art found)** |
| $4$ | $9$ | $595 / 297$ | $2.00336700$ | $2.00386152$ | **Original (no prior art found)** |
| $5$ | $11$ | $2387 / 1193$ | $2.00083822$ | $2.00097278$ | **Original (no prior art found)** |
| $\ge 2$ | $2r+1$ | $2 + \dfrac{6}{7\cdot 4^r - 10}$ | $2 + \frac{6}{7}4^{-r} + O(4^{-2r})$ | $2 + 4^{-r} + O(4^{-2r})$ | **Original infinite odd-$d$ disproof family** |

## Explicit Construction & Proof Mechanism
See `README.md` for the exact formulas of $B_r, A_r, R_r, P_j, P_{2r} = R_r\mathtt{0}R_r, D_r = P_{2r}\mathtt{00}P_{2r}, \sigma_k, \pi_d$. In Lean 4 (`lean/MathProof/RichWords/*.lean`), the proof proceeds via:
1. Inductive proof that $B_r, R_r$ are rich, $R_r$ is $2^+$-free, $|R_r| = (7\cdot 4^r - 16)/6$, and $R_r$ has $2r$ nonempty palindromic prefixes (`B_R_isRich`, `R_overlapFree`, `pal_prefixes_B_R`).
2. Orbit-free structural square descent in $\sigma_k^\omega(A)$ with exact flank invariants `LeftFlankOK`/`RightFlankOK` (`sigma_square_structure`).
3. Droubay–Justin–Pirillo palindromic closure recursion (`isRich_iff_hasUniPalSuffix`) proving infinite richness (`w_odd_isInfRich`).
4. Uniform $2^j$-wing mismatch + $\mathtt{00}$-block synchronization proving `w_odd_avoidsExpGt`, paired with the explicit `i = 1` witness `0 R_r 0 R_r 0` (`w_odd_attainsExp`).
5. Algebraic evaluation at $x_r$ proving $f_r(x_r) < 0$ and `lemma5_strict_disproof`.

## Formal Verification Scope & Computational Evidence
- **Lean 4 (`lean/Challenge.lean`, `lean/Solution.lean`, `lean/MathProof/RichWords/*.lean`, pure kernel, `0 sorry`, `0 native_decide`, `[propext, Classical.choice, Quot.sound]`):** 100% of Theorem 1 (items 1–5 above, up to the external Property 7 citation for $E^*(\mathbf{u}_{4r+1})$) is formally verified for all $r \ge 2$ and independently replayed via `lake comparator` with Lean's kernel, `nanoda_bin`, and `con-ron`.
- **Independent scripts (`scripts/verify.py`, `scripts/verify_infinite_odd_disproof.cpp`):** Deterministically verify $r = 2..5$ (up to 19.6M letters for $d=11$ in C++ and 2.46M letters for $d=9$ in Python), verify exact morphism identity $\pi_d(\sigma_k^t(A))\mathtt{00} = F_r(k+t)$ for $t \ge 0$, verify the `i = 1` witness, and include an explicit regression check confirming that `v1.0.0`'s buggy draft coding $A \mapsto \mathtt{00}B_r$ violates the bound.

## Limitations
- **Upper bound only:** This result proves $\mathrm{RT}(\mathcal{C}_{2r+1}) \le 2 + \frac{6}{7 \cdot 4^r - 10} < E^*(\mathbf{u}_{4r+1})$; the exact repetition threshold $\mathrm{RT}(\mathcal{C}_{2r+1})$ remains open for all $r \ge 2$.
- **External citation bridge:** The equality $E^*(\mathbf{u}_{4r+1}) = 1 + \frac{1}{3 - \lambda}$ is cited externally from Dvořáková & Pelantová (`arXiv:2509.06104` Property 7 / `doi:10.37236/14600`) and is not re-proved inside Lean.
- Even alphabets $d = 2r \ge 6$ are **not** disproved by this family (they remain open).
- Exact asymptotic critical exponent $E^*(\mathbf{w}_{2r+1})$ is **not** formalized in Lean 4 and is therefore omitted from our claimed theorems (removed in v2.0.0).
- `v1.0.0`'s `paper/main.tex` contained a coding error at line 37 and is superseded by this `RESULTS.md` and `lean/MathProof/RichWords/*.lean`.

## References
1. X. Droubay, J. Justin, and G. Pirillo, *Episturmian words and some constructions of de Luca and Rauzy*, Theor. Comput. Sci. **255** (2001), 539–553.
2. J. D. Currie, L. Mol, and N. Rampersad, *The repetition threshold for binary rich words*, RAIRO Theor. Inform. Appl. **54** (2020), Art. 4.
3. J. D. Currie, L. Mol, and J. Peltomäki, *The repetition threshold for ternary rich words*, Electron. J. Combin. **31**(3) (2024), #P3.20.
4. Ľ. Dvořáková and E. Pelantová, *The limit of repetition thresholds of rich sequences*, Electron. J. Combin. **33**(2) (2026), #P2.15; arXiv:2509.06104 (2025-09-07).
5. Ľ. Dvořáková, L. Mol, and E. Pelantová, *An automated approach to structure theorems for minimally repetitive rich words*, arXiv:2611.13676 (2026-11-10).
6. Q. Wu, Zenodo doi:10.5281/zenodo.24580785 (2026-11-27).
7. T. Correia, *A computer-assisted construction of a five-letter rich word with critical exponent 35/17*, Zenodo doi:10.5281/zenodo.24967752 (2026-12-08); https://lefttosolve.com/p/rich-words-threshold-five.
8. `@chelindos-eng`, Lean 4 formalization of Correia's $d = 5$ disproof, `lefttosolve2/open-math-agents` PR #367316 (2026-12-25).

## Date of Public Disclosure
- Initial public GitHub release (`v1.0.0`, commit `7d6a7fbbcf62bdb67f245973cc42b9196edd7cde`): **2026-12-29T16:32:14Z**.
- Corrected & upgraded archival release (`v2.0.0`, fixing draft coding erratum, formalizing exact lower bound + surjectivity + `∃! lam`, removing unproved $E^*$ claim, and adding complete prior-art attribution): **2026-12-29 UTC**.
