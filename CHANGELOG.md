# Changelog

Git history and `v1.0.0` are preserved unmodified. All corrections are disclosed via new commits and versioned releases.

## [2.1.0] - 2026-12-30
- Split the 13,054-line monolithic Lean file into 10 semantic Lean 4 `module` files (`lean/MathProof/RichWords/*.lean`, max 3,026 lines) with byte-identical theorem types and standard axioms (`[propext, Classical.choice, Quot.sound]`).
- Added Palomar-compatible `lean/Challenge.lean` (89 lines, Mathlib-only imports), `lean/Solution.lean`, `lean/comparator.json`, `lean/formalization.yaml` (`agent-reviewed`), `docs/THEOREM_EXPLAINER_EN.md`, and `.github/workflows/palomar-preflight.yml`.
- Updated `AUTHORS.md`, `formalization.yaml`, and `.zenodo.json` to transparently reflect AI-agent proof discovery/formalization/auditing under human project organization and maintenance (`Haotian Wang`), with no human mathematician peer review.

## [2.0.2] - 2026-12-30
- Corrected a closed-form formula typo in `.zenodo.json` metadata description (`ce(w_d) = 2 + 6 / (7 * 4^r - 10)`, matching `RESULTS.md` and `RichWordsOddDisproof.lean`).
- Added Concept DOI `10.5281/zenodo.25777464` to `CITATION.cff` and regenerated `SHA256SUMS`. No changes to Lean 4 proofs or verification scripts.

## [2.0.1] - 2026-12-30
- Transferred repository from `Vvynot/rich-words-odd-disproof` to `VyMath/rich-words-odd-disproof` (GitHub permanently redirects the original URL; full commit and prior release history preserved unchanged).
- Added `.zenodo.json` (`upload_type: "software"`, MIT license, scope boundaries, provenance, and AI-role disclosure) and updated `CITATION.cff` / `README.md` / `REPRODUCIBILITY.md` to canonical `VyMath` URLs for permanent Zenodo DOI archival.
- Regenerated `SHA256SUMS`. No changes to Lean 4 proofs, C++ provers/verifiers, or mathematical theorems.

## [2.0.0] - 2026-12-29
### Critical Errata & Lean 4 Upgrades
- **Fixed fatal draft coding error from `v1.0.0`:** Superseded `v1.0.0`'s `paper/main.tex` (whose line 37 erroneously wrote $A \mapsto \mathtt{00}B_r$ and omitted $P_{2r} = R_r\mathtt{0}R_r, D_r = P_{2r}\mathtt{00}P_{2r}$, violating the bound via $(c\,\mathtt{00}\,B_r\,\mathtt{00})^2 c$). Unified all documentation, scripts, and Lean 4 code on the exact verified coding $\pi_d(A) = \mathtt{00}D_r$, $\pi_d(B) = \mathtt{00}\tau(D_r)$, $\pi_d(\alpha_j) = \mathtt{00}P_j$, $\pi_d(\beta_j) = \mathtt{00}\tau(P_j)$ ($0 \le j \le 2r$).
- **Upgraded `lean/MathProof/RichWordsOddDisproof.lean`:** Added formal pure-kernel proofs of exact lower-bound attainment (`w_odd_attainsExp`, factor $\mathtt{0}R_r\mathtt{0}R_r\mathtt{0}$ at index $i = 1$), full alphabet surjectivity (`w_odd_surj`), and standalone root non-vacuity (`∃! lam`) inside `rich_words_odd_disproof`.
- **Removed unproved $E^*(\mathbf{w}_d) = E^*(\mathbf{u}_{2d+1})$ claim** from documentation and verification scripts; distinguished $\mathrm{ce}$, $E^*$, and $\mathrm{RT}$ clearly.
- **Completed prior-art citations:** Corrected Correia's Zenodo title (`10.5281/zenodo.24967752`, Dec 8, 2026), credited `@chelindos-eng` (`lefttosolve.com`, Dec 25, 2026) for the first Lean 4 formalization of $d = 5$, credited Qianghao Wu (`10.5281/zenodo.24580785`, Nov 27, 2026), and attributed Conjecture 1.1 to Dvořáková & Pelantová (*EJC* 2026, Conjecture 3).
- **Fixed `W[1]` indexing quirk** in `scripts/verify.py` and `scripts/verify_infinite_odd_disproof.cpp` (now matching `M r n` for all $t \ge 0$) and added an explicit regression test for the `v1.0.0` buggy coding.
- Added standardized 10-file evidence suite, clean-room Lean build log, and GitHub Actions CI.

## [1.0.0] - 2026-12-29 (Historical Initial Release)
- Commit: `7d6a7fbbcf62bdb67f245973cc42b9196edd7cde` (GitHub release published `2026-12-29T16:32:14Z`).
- Known errata in v1.0.0 (fixed in v2.0.0): `paper/main.tex` L37 gave the wrong coding $A \mapsto \mathtt{00}B_r$ (while `RichWordsOddDisproof.lean` already used the correct coding); Lean lacked the lower-bound attainment proof; `README.md`/`paper/main.tex`/`verify.py` asserted unproved $E^*(\mathbf{w}_d) = E^*(\mathbf{u}_{2d+1})$; omitted `@chelindos-eng` (Dec 25, 2026) and Wu (Nov 27, 2026).
