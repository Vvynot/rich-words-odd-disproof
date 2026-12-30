module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Infix
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-!
# Odd-Alphabet Disproof of the Rich-Word Repetition Threshold Conjecture

For every odd alphabet size `d = 2r + 1 ≥ 5` (`r ≥ 2`), this statement exhibits
an infinite rich word `w : ℕ → ℕ` using all `2r + 1` letters `{0, ..., 2r}`
whose exact critical exponent is `ce(w) = p / q = 2 + 6 / (7 * 4^r - 10)`
(strictly below `1 + 1 / (3 - λ)` where `λ > 2` is the unique real root of
`x^(2r+1) - 2 x^(2r) - 1 = 0`).

External citation bridge: by Dvořáková & Pelantová (*Electron. J. Combin.*
33(2) 2026 #P2.15, `doi:10.37236/14600`, `arXiv:2509.06104`, Property 7;
restated as Conjecture 1.1 in Dvořáková, Mol, & Pelantová `arXiv:2611.13676`),
`E*(u_{4r+1}) = 1 + 1 / (3 - λ)`. That identification of `E*(u_{4r+1})` is an
external mathematical citation and is not re-proved inside Lean. This theorem
establishes the strict upper bound `RT(C_{2r+1}) ≤ ce(w) < 1 + 1 / (3 - λ)`
(disproving Conjecture 1.1 for all odd `d ≥ 5`); the exact value of
`RT(C_{2r+1})` remains open.
-/

namespace RichWordsOddDisproof

/-- A finite word `u` is a palindrome iff `u.reverse = u`. -/
def IsPal {α : Type*} (u : List α) : Prop :=
  u.reverse = u

/-- All contiguous factors (sublists) of a finite word `w`, listed with multiplicity. -/
def factorsList {α : Type*} (w : List α) : List (List α) :=
  (List.range (w.length + 1)).flatMap fun i =>
    (List.range (w.length - i + 1)).map fun m => (w.drop i).take m

/-- The finite set of distinct palindromic factors of `w` (including the empty word `[]`). -/
def palFactors {α : Type*} [DecidableEq α] (w : List α) : Finset (List α) :=
  (factorsList w).toFinset.filter (fun u => u.reverse = u)

/-- A finite word `w` is rich iff it contains `|w| + 1` distinct palindromic factors. -/
def IsRich {α : Type*} [DecidableEq α] (w : List α) : Prop :=
  (palFactors w).card = w.length + 1

/-- Length-`m` contiguous factor of an infinite word `w : ℕ → α` starting at index `i`. -/
def factor {α : Type*} (w : ℕ → α) (i m : ℕ) : List α :=
  List.ofFn (fun j : Fin m => w (i + j.val))

/-- An infinite word `w` is rich iff every finite factor of `w` is rich. -/
def IsInfRich {α : Type*} [DecidableEq α] (w : ℕ → α) : Prop :=
  ∀ i m, IsRich (factor w i m)

/-- A finite word `u` has period `t > 0` iff `u[i] = u[i + t]` whenever `i + t < u.length`. -/
def HasPeriod {α : Type*} (u : List α) (t : ℕ) : Prop :=
  0 < t ∧ ∀ i (hi : i + t < u.length),
    u[i]'(Nat.lt_of_le_of_lt (Nat.le_add_right i t) hi) = u[i + t]'hi

/-- An infinite word `w` avoids every fractional exponent strictly greater than `p / q`,
    i.e., `ce(w) ≤ p / q`. -/
def AvoidsExpGt {α : Type*} (w : ℕ → α) (p q : ℕ) : Prop :=
  ∀ i m t, HasPeriod (factor w i m) t → q * m ≤ p * t

/-- Characteristic polynomial `f_r(x) = x^(2r+1) - 2 x^(2r) - 1` whose unique real root
    `λ > 2` determines `E*(u_{4r+1}) = 1 + 1 / (3 - λ)`. -/
def charPoly (r : ℕ) (x : ℝ) : ℝ :=
  x ^ (2 * r + 1) - 2 * x ^ (2 * r) - 1

/-- For every `r ≥ 2` (odd alphabet size `d = 2r + 1 ≥ 5`), there exist an infinite
    `(2r + 1)`-ary rich word `w` using every letter in `{0, ..., 2r}` and integers
    `p, q` (`q > 0`) such that `w` has exact critical exponent `p / q = 2 + 6 / (7 * 4^r - 10)`
    (avoiding exponents `> p / q` and attaining `m = p, t = q`), `charPoly r` has a unique
    real root `λ > 2`, and `p / q < 1 + 1 / (3 - λ)`. -/
theorem rich_words_odd_disproof (r : ℕ) (hr : 2 ≤ r) :
    ∃ (w : ℕ → ℕ) (p q : ℕ),
      0 < q ∧
      (∀ i, w i < 2 * r + 1) ∧
      (∀ c, c < 2 * r + 1 → ∃ i, w i = c) ∧
      IsInfRich w ∧
      AvoidsExpGt w p q ∧
      (∃ i m t, HasPeriod (factor w i m) t ∧ m = p ∧ t = q) ∧
      (∃! lam : ℝ, 2 < lam ∧ charPoly r lam = 0) ∧
      ∀ lam : ℝ, 2 < lam → charPoly r lam = 0 →
        (p : ℝ) / (q : ℝ) = (2 : ℝ) + 6 / (7 * (4 : ℝ) ^ r - 10) ∧
        (p : ℝ) / (q : ℝ) < 1 + 1 / (3 - lam) := by
  sorry

end RichWordsOddDisproof
