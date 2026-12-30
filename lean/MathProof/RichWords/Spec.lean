module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Infix
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-!
# Shared Specification Definitions

Exact shared definitions matching `Challenge.lean` (with identical Mathlib-only
imports) so every constant referenced in `RichWordsOddDisproof.rich_words_odd_disproof`
elaborates identically in `Challenge` and `Solution`.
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

end RichWordsOddDisproof
