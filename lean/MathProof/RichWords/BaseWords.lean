module

public import MathProof.RichWords.Defs
import Mathlib.Tactic

@[expose] public section

/-!
# Lemma 1: Inductive `2^+`-Free Rich Palindromes `B_r`, `A_r`, `R_r`

Constructs the inductive palindrome family `B r`, `A r`, `R r` (`r ≥ 2`), proves
`6 * (R r).length = 7 * 4^r - 16`, richness (`B_R_isRich`), `2^+`-freeness
(`R_overlapFree`), and characterizes all `2r` nonempty palindromic prefixes `P r j`.
-/

namespace RichWordsOddDisproof

/-! ## Section 3: Lemma 1 (Inductive `2^+`-Free Rich Palindromes `B_r`, `A_r`, `R_r`) -/

/-- Inductive family `B_r` over `{1, ..., r}` for `r ≥ 2`:
    `B 2 = 12122121`, `A r = B (r-1) r B (r-1)`, `B r = A r r r A r`. -/
def B : ℕ → List ℕ
  | 0 => []
  | 1 => []
  | 2 => [1, 2, 1, 2, 2, 1, 2, 1]
  | r + 3 =>
    let b := B (r + 2)
    let a := b ++ [r + 3] ++ b
    a ++ [r + 3, r + 3] ++ a

/-- Intermediate palindrome `A r = B (r - 1) ++ [r] ++ B (r - 1)` for `r ≥ 3`. -/
def A (r : ℕ) : List ℕ :=
  B (r - 1) ++ [r] ++ B (r - 1)

/-- Main `2^+`-free rich palindrome `R r = B r ++ B r` for `r ≥ 2`. -/
def R (r : ℕ) : List ℕ :=
  B r ++ B r

lemma B_two : B 2 = [1, 2, 1, 2, 2, 1, 2, 1] := rfl

lemma A_succ (r : ℕ) : A (r + 1) = B r ++ [r + 1] ++ B r := rfl

lemma B_succ {r : ℕ} (hr : 2 ≤ r) :
    B (r + 1) = A (r + 1) ++ [r + 1, r + 1] ++ A (r + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [Nat.add_comm 2 m]
  rfl

lemma R_def (r : ℕ) : R r = B r ++ B r := rfl

lemma B_length_formula {r : ℕ} (hr : 2 ≤ r) :
    12 * (B r).length = 7 * 4 ^ r - 16 := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [B_succ hm, A_succ]
    simp only [List.length_append, List.length_cons, List.length_nil]
    have h4 : 16 ≤ 4 ^ m := by
      calc 16 = 4 ^ 2 := by norm_num
        _ ≤ 4 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    rw [pow_succ]
    omega

lemma R_length_formula {r : ℕ} (hr : 2 ≤ r) :
    6 * (R r).length = 7 * 4 ^ r - 16 := by
  have hb := B_length_formula hr
  rw [R_def, List.length_append]
  omega

lemma B_length_ge_eight {r : ℕ} (hr : 2 ≤ r) : 8 ≤ (B r).length := by
  have hb := B_length_formula hr
  have h4 : 16 ≤ 4 ^ r := by
    calc 16 = 4 ^ 2 := by norm_num
      _ ≤ 4 ^ r := Nat.pow_le_pow_right (by norm_num) hr
  omega

lemma R_length_ge_sixteen {r : ℕ} (hr : 2 ≤ r) : 16 ≤ (R r).length := by
  have hb := B_length_ge_eight hr
  rw [R_def, List.length_append]
  omega

lemma B_mem_bounds {r : ℕ} (hr : 2 ≤ r) {c : ℕ} (hc : c ∈ B r) :
    1 ≤ c ∧ c ≤ r := by
  induction r, hr using Nat.le_induction with
  | base =>
    rw [B_two] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    omega
  | succ m hm ih =>
    rw [B_succ hm, A_succ] at hc
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with (((h | rfl) | h) | (rfl | rfl)) | ((h | rfl) | h)
    all_goals try exact ⟨by omega, by omega⟩
    all_goals have := ih h; omega

lemma R_mem_bounds {r : ℕ} (hr : 2 ≤ r) {c : ℕ} (hc : c ∈ R r) :
    1 ≤ c ∧ c ≤ r := by
  rw [R_def, List.mem_append] at hc
  rcases hc with h | h <;> exact B_mem_bounds hr h

lemma not_mem_B_succ {r : ℕ} (hr : 2 ≤ r) : r + 1 ∉ B r := by
  intro h
  have := B_mem_bounds hr h
  omega

lemma zero_not_mem_R {r : ℕ} (hr : 2 ≤ r) : 0 ∉ R r := by
  intro h
  have := R_mem_bounds hr h
  omega

lemma B_isPal {r : ℕ} (hr : 2 ≤ r) : IsPal (B r) := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [B_succ hm]
    have ha : IsPal (A (m + 1)) := by
      rw [A_succ]
      have h := isPal_append_reverse (B m) [m + 1] (isPal_singleton (m + 1))
      rwa [ih] at h
    have h := isPal_append_reverse (A (m + 1)) [m + 1, m + 1] rfl
    rwa [ha] at h

lemma A_isPal {r : ℕ} (hr : 3 ≤ r) : IsPal (A r) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hr
  have hm : 2 ≤ m + 2 := by omega
  have hrew : 3 + m = (m + 2) + 1 := by omega
  rw [hrew, A_succ]
  have h := isPal_append_reverse (B (m + 2)) [m + 3] (isPal_singleton (m + 3))
  rwa [B_isPal hm] at h

lemma R_isPal {r : ℕ} (hr : 2 ≤ r) : IsPal (R r) := by
  unfold IsPal
  rw [R_def, List.reverse_append, B_isPal hr]

lemma B_head? {r : ℕ} (hr : 2 ≤ r) : (B r).head? = some 1 := by
  induction r, hr using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [B_succ hm, A_succ]
    have hne : B m ≠ [] := by
      intro h; have := B_length_ge_eight hm; rw [h] at this; simp at this
    simp [ih]

lemma getElem_of_getElem?_eq_some {α : Type*} {l : List α} {i : ℕ} {a : α}
    (hi : i < l.length) (h : l[i]? = some a) : l[i]'hi = a := by
  rw [List.getElem?_eq_getElem hi] at h
  exact Option.some.inj h

lemma B_getElem_zero {r : ℕ} (hr : 2 ≤ r) :
    (B r)[0]'(by have := B_length_ge_eight hr; omega) = 1 := by
  apply getElem_of_getElem?_eq_some
  rw [← List.head?_eq_getElem?]
  exact B_head? hr

lemma R_getElem_zero {r : ℕ} (hr : 2 ≤ r) :
    (R r)[0]'(by have := R_length_ge_sixteen hr; omega) = 1 := by
  apply getElem_of_getElem?_eq_some
  rw [R_def, List.getElem?_append_left (by have := B_length_ge_eight hr; omega),
      List.getElem?_eq_getElem (by have := B_length_ge_eight hr; omega)]
  exact congrArg some (B_getElem_zero hr)

/-! ### Decidable checkers for the finite base case `r = 2` (`|R 2| = 16`) -/

private def isInfixBool (u w : List ℕ) : Bool :=
  (List.range (w.length + 1)).any fun i => (w.drop i).take u.length == u

private lemma isInfixBool_eq_true_iff (u w : List ℕ) :
    isInfixBool u w = true ↔ u <:+: w := by
  simp only [isInfixBool, List.any_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨i, _, hi⟩
    refine ⟨w.take i, w.drop (i + u.length), ?_⟩
    calc w.take i ++ u ++ w.drop (i + u.length)
        = w.take i ++ (w.drop i).take u.length ++ w.drop (i + u.length) := by rw [hi]
      _ = w.take (i + u.length) ++ w.drop (i + u.length) := by rw [List.take_add]
      _ = w := List.take_append_drop _ _
  · rintro ⟨s, t, rfl⟩
    refine ⟨s.length, by simp, ?_⟩
    simp

private def checkHasUniPalSuffix (w : List ℕ) : Bool :=
  (List.range w.length).all fun k =>
    let p := w.take (k + 1)
    let p' := p.dropLast
    (List.range (k + 1)).any fun i =>
      let s := p.drop i
      decide (s.reverse = s) && !isInfixBool s p'

private lemma hasUniPalSuffix_of_check {w : List ℕ} (h : checkHasUniPalSuffix w = true) :
    HasUniPalSuffix w := by
  intro n h1 hle
  simp only [checkHasUniPalSuffix, List.all_eq_true, List.mem_range, List.any_eq_true,
    Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  rcases h (n - 1) (by omega) with ⟨i, hi, hpal, hnot⟩
  have hn : n - 1 + 1 = n := by omega
  rw [hn] at hi hpal hnot
  let p := w.take n
  let s := p.drop i
  refine ⟨s, ?_, hpal, List.drop_suffix i p, ?_⟩
  · intro hs
    have hlen : s.length = p.length - i := List.length_drop
    have hplen : p.length = n := List.length_take_of_le hle
    rw [hs] at hlen
    simp at hlen
    omega
  · intro hinf
    have := (isInfixBool_eq_true_iff s p.dropLast).mpr hinf
    rw [this] at hnot
    exact Bool.noConfusion hnot

private def checkOverlapFree (w : List ℕ) : Bool :=
  (List.range w.length).all fun a =>
    (List.range w.length).all fun p0 =>
      let p := p0 + 1
      if a + 2 * p + 1 ≤ w.length then
        (List.range (p + 1)).any fun j => w[a + j]? != w[a + j + p]?
      else true

private lemma overlapFree_of_check {w : List ℕ} (h : checkOverlapFree w = true) :
    OverlapFree w := by
  intro u hu t ⟨ht0, hper⟩
  by_contra hgt
  push Not at hgt
  rcases hu with ⟨pre, suf, hps⟩
  have ha_lt : pre.length < w.length := by
    have := congrArg List.length hps; simp only [List.length_append] at this; omega
  have ht_lt : t - 1 < w.length := by
    have := congrArg List.length hps; simp only [List.length_append] at this; omega
  simp only [checkOverlapFree, List.all_eq_true, List.mem_range] at h
  have h1 := h pre.length ha_lt (t - 1) ht_lt
  have ht_eq : t - 1 + 1 = t := by omega
  rw [ht_eq] at h1
  have hbound : pre.length + 2 * t + 1 ≤ w.length := by
    have := congrArg List.length hps; simp only [List.length_append] at this; omega
  rw [if_pos hbound, List.any_eq_true] at h1
  rcases h1 with ⟨j, hj, hne⟩
  rw [List.mem_range] at hj
  have hj_u : j + t < u.length := by omega
  have hget1 : w[pre.length + j]? = some (u[j]'(by omega)) := by
    rw [← hps, List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _)]
    simp only [Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega)]
  have hget2 : w[pre.length + j + t]? = some (u[j + t]'hj_u) := by
    rw [← hps, List.append_assoc, Nat.add_assoc, List.getElem?_append_right (Nat.le_add_right _ _)]
    simp only [Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left hj_u, List.getElem?_eq_getElem hj_u]
  rw [hget1, hget2, hper j hj_u] at hne
  simp at hne

private lemma R_two_isRich : IsRich (R 2) := by
  rw [isRich_iff_hasUniPalSuffix]
  apply hasUniPalSuffix_of_check
  decide

private lemma R_two_overlapFree : OverlapFree (R 2) := by
  apply overlapFree_of_check
  decide

/-! ### Helper: element-avoiding factors of separated concatenations -/

lemma infix_of_not_mem_sep {α : Type*} {u x y : List α} {a : α}
    (ha : a ∉ u) (h : u <:+: x ++ [a] ++ y) :
    u <:+: x ∨ u <:+: y := by
  rcases h with ⟨s, t, hst⟩
  by_cases hle : s.length + u.length ≤ x.length
  · left
    refine ⟨s, (x.drop (s.length + u.length)), ?_⟩
    have h1 := congrArg (List.take x.length) hst
    have h1_rhs : (x ++ [a] ++ y).take x.length = x := by
      rw [List.append_assoc, List.take_left]
    rw [h1_rhs] at h1
    have h2 : (s ++ u ++ t).take x.length = s ++ u ++ t.take (x.length - (s.length + u.length)) := by
      rw [List.take_append]
      have hle' : (s ++ u).length ≤ x.length := by simp; omega
      rw [List.take_of_length_le hle']
      simp [List.length_append]
    rw [h2] at h1
    have h3 := congrArg (List.drop (s.length + u.length)) h1
    have hlen : (s ++ u).length = s.length + u.length := List.length_append
    rw [← hlen, List.drop_left, hlen] at h3
    rw [← h3, h1]
  · by_cases hge : x.length + 1 ≤ s.length
    · right
      refine ⟨s.drop (x.length + 1), t, ?_⟩
      have h1 := congrArg (List.drop (x.length + 1)) hst
      have hlen : (x ++ [a]).length = x.length + 1 := by simp
      have h1_rhs : (x ++ [a] ++ y).drop (x.length + 1) = y := by
        rw [← hlen, List.drop_left]
      rw [h1_rhs] at h1
      have h2 : (s ++ u ++ t).drop (x.length + 1) = s.drop (x.length + 1) ++ u ++ t := by
        rw [List.append_assoc, List.drop_append_of_le_length hge, List.append_assoc]
      rw [h2] at h1
      exact h1
    · exfalso
      have hs_le : s.length ≤ x.length := by omega
      have hidx : x.length - s.length < u.length := by omega
      have hget1 : (x ++ [a] ++ y)[x.length]? = some a := by
        rw [List.getElem?_append_left (by simp), List.getElem?_append_right (le_refl _)]
        simp
      have hget2 : (s ++ u ++ t)[x.length]? = some (u[x.length - s.length]'hidx) := by
        rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right hs_le,
            List.getElem?_eq_getElem hidx]
      rw [hst] at hget2
      have heq : a = u[x.length - s.length]'hidx := Option.some.inj (hget1.symm.trans hget2)
      exact ha (heq ▸ List.getElem_mem hidx)

/-- Index characterization of `r + 1` inside `R (r + 1)` (`L = (B r).length`). -/
def isRIdx (L x : ℕ) : Prop :=
  x = L ∨ x = 2 * L + 1 ∨ x = 2 * L + 2 ∨ x = 3 * L + 3 ∨
  x = 5 * L + 4 ∨ x = 6 * L + 5 ∨ x = 6 * L + 6 ∨ x = 7 * L + 7

lemma R_succ_expand {r : ℕ} (hr : 2 ≤ r) :
    R (r + 1) =
      B r ++ [r + 1] ++ B r ++ [r + 1] ++ [r + 1] ++ B r ++ [r + 1] ++ B r ++
      B r ++ [r + 1] ++ B r ++ [r + 1] ++ [r + 1] ++ B r ++ [r + 1] ++ B r := by
  rw [R_def, B_succ hr, A_succ]
  simp [List.append_assoc]

lemma R_succ_getElem?_eq_iff {r : ℕ} (hr : 2 ≤ r) {x : ℕ} (hx : x < (R (r + 1)).length) :
    (R (r + 1))[x]? = some (r + 1) ↔ isRIdx (B r).length x := by
  set L := (B r).length
  have hnot : ∀ i, (B r)[i]? ≠ some (r + 1) := fun i heq =>
    not_mem_B_succ hr (List.mem_of_getElem? heq)
  have hA_len : (A (r + 1)).length = 2 * L + 1 := by
    rw [A_succ]; simp [L]; omega
  have hB_len : (B (r + 1)).length = 4 * L + 4 := by
    rw [B_succ hr]; simp [hA_len]; omega
  have hA_iff : ∀ y, y < (A (r + 1)).length →
      ((A (r + 1))[y]? = some (r + 1) ↔ y = L) := by
    intro y hy
    rw [A_succ]
    by_cases h1 : y < L
    · rw [List.getElem?_append_left (by simp [L]; omega), List.getElem?_append_left h1]
      exact ⟨fun h => absurd h (hnot y), fun h => by omega⟩
    · by_cases h2 : y = L
      · subst h2
        rw [List.getElem?_append_left (by simp [L]), List.getElem?_append_right (le_refl _)]
        simp
      · rw [List.getElem?_append_right (by simp; omega)]
        exact ⟨fun h => absurd h (hnot _), fun h => by omega⟩
  have hB_iff : ∀ y, y < (B (r + 1)).length →
      ((B (r + 1))[y]? = some (r + 1) ↔ y = L ∨ y = 2 * L + 1 ∨ y = 2 * L + 2 ∨ y = 3 * L + 3) := by
    intro y hy
    rw [B_succ hr]
    by_cases h1 : y < 2 * L + 1
    · rw [List.getElem?_append_left (by simp [hA_len]; omega),
          List.getElem?_append_left (by omega)]
      rw [hA_iff y (by omega)]
      omega
    · by_cases h2 : y = 2 * L + 1
      · subst h2
        rw [List.getElem?_append_left (by simp [hA_len]),
            List.getElem?_append_right (by omega)]
        simp [hA_len]
      · by_cases h3 : y = 2 * L + 2
        · subst h3
          rw [List.getElem?_append_left (by simp [hA_len]),
              List.getElem?_append_right (by omega)]
          have hsub : 2 * L + 2 - (A (r + 1)).length = 1 := by omega
          simp [hsub]
        · rw [List.getElem?_append_right (by simp [hA_len]; omega)]
          have hsub : y - (A (r + 1) ++ [r + 1, r + 1]).length = y - (2 * L + 3) := by
            simp [hA_len]
          rw [hsub, hA_iff (y - (2 * L + 3)) (by omega)]
          omega
  rw [R_def]
  by_cases h1 : x < 4 * L + 4
  · rw [List.getElem?_append_left (by omega), hB_iff x (by omega)]
    unfold isRIdx; omega
  · rw [List.getElem?_append_right (by omega)]
    have hsub : x - (B (r + 1)).length = x - (4 * L + 4) := by omega
    rw [hsub, hB_iff (x - (4 * L + 4)) (by rw [R_def, List.length_append] at hx; omega)]
    unfold isRIdx; omega

lemma R_succ_getElem_eq_iff {r : ℕ} (hr : 2 ≤ r) {x : ℕ} (hx : x < (R (r + 1)).length) :
    (R (r + 1))[x]'hx = r + 1 ↔ isRIdx (B r).length x := by
  rw [← R_succ_getElem?_eq_iff hr hx, List.getElem?_eq_getElem hx]
  exact Option.some_inj.symm

/-- Helper: `r + 1` occurs only once in `A (r + 1)`. -/
lemma A_succ_not_infix_two_r {r : ℕ} (hr : 2 ≤ r) :
    ¬ ([r + 1] ++ B r ++ [r + 1] <:+: A (r + 1)) := by
  rintro ⟨s, t, hst⟩
  have hlen : s.length + ((B r).length + 2) + t.length = 2 * (B r).length + 1 := by
    have := congrArg List.length hst
    rw [A_succ] at this
    simp only [List.length_append, List.length_singleton] at this
    omega
  have hget : ∀ k, (A (r + 1))[k]? = some (r + 1) → k = (B r).length := by
    intro k heq
    have hnot : ∀ i, (B r)[i]? ≠ some (r + 1) := fun i h =>
      not_mem_B_succ hr (List.mem_of_getElem? h)
    rw [A_succ] at heq
    by_cases h1 : k < (B r).length
    · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left h1] at heq
      exact absurd heq (hnot k)
    · by_cases h2 : k = (B r).length
      · exact h2
      · rw [List.getElem?_append_right (by simp; omega)] at heq
        exact absurd heq (hnot _)
  have h1 : (A (r + 1))[s.length]? = some (r + 1) := by
    rw [← hst, List.getElem?_append_left (by simp), List.getElem?_append_right (le_refl _)]
    simp
  have h2 : (A (r + 1))[s.length + (B r).length + 1]? = some (r + 1) := by
    rw [← hst, List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by omega)]
    have : s.length + (B r).length + 1 - s.length = (B r).length + 1 := by omega
    rw [this, List.getElem?_append_right (by simp)]
    simp
  have e1 := hget _ h1
  have e2 := hget _ h2
  omega

/-- Inductive richness of `B r` and `R r` for all `r ≥ 2`. -/
theorem B_R_isRich {r : ℕ} (hr : 2 ≤ r) : IsRich (B r) ∧ IsRich (R r) := by
  induction r, hr using Nat.le_induction with
  | base =>
    exact ⟨R_two_isRich.of_infix ⟨[], B 2, by simp [R_def]⟩, R_two_isRich⟩
  | succ m hm ih =>
    rcases ih with ⟨ihB, ihR⟩
    set L := (B m).length
    have hL : 8 ≤ L := B_length_ge_eight hm
    -- 1. A (m + 1) is rich via palClosure of B m ++ [m + 1]
    have hA_rich : IsRich (A (m + 1)) := by
      have h1 : IsRich (B m ++ [m + 1]) := by
        apply ihB.append_singleton [m + 1] (by simp) (isPal_singleton _) (List.suffix_append _ _)
        intro hinf
        exact not_mem_B_succ hm (hinf.subset (by simp))
      have h2 := h1.palClosure (by simp) (isPal_singleton (m + 1)) (by
        rw [List.dropLast_concat]
        intro hinf
        exact not_mem_B_succ hm (hinf.subset (by simp)))
      rw [B_isPal hm] at h2
      simpa [A_succ, List.append_assoc] using h2
    -- 2. B (m + 1) is rich via palClosure of A (m + 1) ++ [m + 1, m + 1]
    have hB_rich : IsRich (B (m + 1)) := by
      have hA1_rich : IsRich (A (m + 1) ++ [m + 1]) := by
        apply hA_rich.append_singleton ([m + 1] ++ B m ++ [m + 1]) (by simp)
        · have hp := isPal_append_reverse [m + 1] (B m) (B_isPal hm)
          simpa [List.append_assoc] using hp
        · refine ⟨B m, ?_⟩
          simp [A_succ, List.append_assoc]
        · exact A_succ_not_infix_two_r hm
      have hno_rr : ¬ ([m + 1, m + 1] <:+: A (m + 1) ++ [m + 1]) := by
        rintro ⟨s, t, hst⟩
        have hlen : s.length + 2 + t.length = 2 * L + 2 := by
          have := congrArg List.length hst
          rw [A_succ] at this; simp [L] at this; omega
        have hget : ∀ k, k < 2 * L + 2 →
            (A (m + 1) ++ [m + 1])[k]? = some (m + 1) → k = L ∨ k = 2 * L + 1 := by
          intro k hk heq
          by_cases hlt : k < 2 * L + 1
          · rw [List.getElem?_append_left (by rw [A_succ]; simp [L]; omega)] at heq
            have hnot : ∀ i, (B m)[i]? ≠ some (m + 1) := fun i h =>
              not_mem_B_succ hm (List.mem_of_getElem? h)
            rw [A_succ] at heq
            by_cases h1 : k < L
            · rw [List.getElem?_append_left (by simp [L]; omega), List.getElem?_append_left h1] at heq
              exact absurd heq (hnot k)
            · by_cases h2 : k = L
              · exact Or.inl h2
              · rw [List.getElem?_append_right (by simp [L]; omega)] at heq
                exact absurd heq (hnot _)
          · right; omega
        have g1 : (A (m + 1) ++ [m + 1])[s.length]? = some (m + 1) := by
          rw [← hst, List.getElem?_append_left (by simp), List.getElem?_append_right (le_refl _)]
          simp
        have g2 : (A (m + 1) ++ [m + 1])[s.length + 1]? = some (m + 1) := by
          rw [← hst, List.getElem?_append_left (by simp), List.getElem?_append_right (by omega)]
          have : s.length + 1 - s.length = 1 := by omega
          simp [this]
        have e1 := hget _ (by omega) g1
        have e2 := hget _ (by omega) g2
        omega
      have hA2_rich : IsRich (A (m + 1) ++ [m + 1, m + 1]) := by
        have hrew : A (m + 1) ++ [m + 1, m + 1] = (A (m + 1) ++ [m + 1]) ++ [m + 1] := by simp
        rw [hrew]
        apply hA1_rich.append_singleton [m + 1, m + 1] (by simp) rfl
        · refine ⟨A (m + 1), by simp⟩
        · exact hno_rr
      have hcl := hA2_rich.palClosure (by simp) (rfl : IsPal [m + 1, m + 1]) (by
        have hdl : (A (m + 1) ++ [m + 1, m + 1]).dropLast = A (m + 1) ++ [m + 1] := by
          rw [List.dropLast_append_of_ne_nil (by simp)]; rfl
        rw [hdl]; exact hno_rr)
      have hApal : IsPal (A (m + 1)) := A_isPal (by omega)
      rw [hApal] at hcl
      simpa [B_succ hm, List.append_assoc] using hcl
    -- 3. R (m + 1) is rich: first B (m + 1) ++ B m, then + [m + 1], then palClosure!
    have hR_rich : IsRich (R (m + 1)) := by
      -- Step 3a: B (m + 1) ++ B m is rich
      have hBB_rich : IsRich (B (m + 1) ++ B m) := by
        rw [isRich_iff_hasUniPalSuffix]
        intro n h1 hle
        by_cases hn : n ≤ (B (m + 1)).length
        · rw [List.take_append_of_le_length hn]
          exact (isRich_iff_hasUniPalSuffix _).mp hB_rich n h1 hn
        · set t := n - (B (m + 1)).length
          have ht1 : 1 ≤ t := by omega
          have htle : t ≤ L := by
            simp only [List.length_append] at hle; omega
          have hR_uni := (isRich_iff_hasUniPalSuffix _).mp ihR (L + t) (by omega)
            (by rw [R_def, List.length_append]; omega)
          rcases hR_uni with ⟨u, hu_ne, hu_pal, hu_suf, hu_not⟩
          have htake_R : (R m).take (L + t) = B m ++ (B m).take t := by
            rw [R_def, List.take_append]
            have : (B m).take (L + t) = B m := List.take_of_length_le (by omega)
            rw [this]
            simp [L]
          rw [htake_R] at hu_suf hu_not
          have htake_BB : (B (m + 1) ++ B m).take n = B (m + 1) ++ (B m).take t := by
            have hn_eq : n = (B (m + 1)).length + t := by omega
            rw [hn_eq, List.take_append]
            rw [List.take_of_length_le (Nat.le_add_right _ _)]
            simp
          have hpref_B : B (m + 1) = (A (m + 1) ++ [m + 1, m + 1] ++ B m ++ [m + 1]) ++ B m := by
            rw [B_succ hm, A_succ]; simp [List.append_assoc]
          refine ⟨u, hu_ne, hu_pal, ?_, ?_⟩
          · rw [htake_BB, hpref_B, List.append_assoc]
            exact hu_suf.trans (List.suffix_append _ _)
          · rw [htake_BB]
            have ht_ne : (B m).take t ≠ [] := by
              intro h; have := congrArg List.length h
              rw [List.length_take_of_le htle] at this; simp at this; omega
            rw [List.dropLast_append_of_ne_nil ht_ne]
            rw [List.dropLast_append_of_ne_nil ht_ne] at hu_not
            intro hinf
            -- u has no (m + 1) because u is a factor of R m
            have hu_no : m + 1 ∉ u := by
              intro hmem
              have hu_in_R : u <:+: R m :=
                hu_suf.isInfix.trans (htake_R ▸ (List.take_prefix (L + t) (R m)).isInfix)
              exact not_mem_B_succ hm (by
                have hbd := R_mem_bounds hm (hu_in_R.subset hmem)
                omega)
            have hdecomp : B (m + 1) ++ ((B m).take t).dropLast =
                (B m ++ [m + 1] ++ B m ++ [m + 1] ++ [m + 1] ++ B m) ++ [m + 1] ++
                  (B m ++ ((B m).take t).dropLast) := by
              rw [B_succ hm, A_succ]; simp [List.append_assoc]
            rw [hdecomp] at hinf
            have hu_not_B : ¬ (u <:+: B m) := fun h =>
              hu_not (h.trans ⟨[], ((B m).take t).dropLast, by simp⟩)
            rcases infix_of_not_mem_sep hu_no hinf with hleft | hright
            · rcases infix_of_not_mem_sep hu_no (by simpa [List.append_assoc] using hleft :
                  u <:+: (B m ++ [m + 1] ++ B m ++ [m + 1]) ++ [m + 1] ++ B m) with hleft2 | hB3
              · rcases infix_of_not_mem_sep hu_no (by simpa [List.append_assoc] using hleft2 :
                    u <:+: (B m ++ [m + 1] ++ B m) ++ [m + 1] ++ []) with hleft3 | hnil
                · rcases infix_of_not_mem_sep hu_no hleft3 with hB1 | hB2
                  · exact hu_not_B hB1
                  · exact hu_not_B hB2
                · exact hu_ne (List.infix_nil.mp hnil)
              · exact hu_not_B hB3
            · exact hu_not hright
      -- Step 3b: [m+1] ++ R m ++ [m+1] does not occur in B (m + 1) ++ B m
      have hno_rRr : ¬ ([m + 1] ++ R m ++ [m + 1] <:+: B (m + 1) ++ B m) := by
        rintro ⟨s, t, hst⟩
        have hlen_BB : (B (m + 1) ++ B m).length = 5 * L + 4 := by
          rw [List.length_append, B_succ hm, A_succ]; simp [L]; omega
        have hlen_R : (R m).length = 2 * L := by rw [R_def, List.length_append]; omega
        have hs_le : s.length + 2 * L + 2 ≤ 5 * L + 4 := by
          have := congrArg List.length hst
          rw [hlen_BB] at this
          simp only [List.length_append, List.length_singleton, hlen_R] at this
          omega
        have hsub : B (m + 1) ++ B m <+: R (m + 1) := by
          refine ⟨[m + 1] ++ B m ++ [m + 1, m + 1] ++ A (m + 1), ?_⟩
          rw [R_def, B_succ hm, A_succ]; simp [List.append_assoc]
        have hget : ∀ k, k < 5 * L + 4 →
            (B (m + 1) ++ B m)[k]? = some (m + 1) → isRIdx L k := by
          intro k hk heq
          rcases hsub with ⟨rest, hrest⟩
          have hk' : k < (R (m + 1)).length := by
            rw [← hrest, List.length_append, hlen_BB]; omega
          have heq' : (R (m + 1))[k]? = some (m + 1) := by
            rw [← hrest, List.getElem?_append_left (by omega)]; exact heq
          exact (R_succ_getElem?_eq_iff hm hk').mp heq'
        have g1 : (B (m + 1) ++ B m)[s.length]? = some (m + 1) := by
          rw [← hst, List.getElem?_append_left (by simp [hlen_R]),
              List.getElem?_append_right (le_refl _)]
          simp
        have g2 : (B (m + 1) ++ B m)[s.length + 2 * L + 1]? = some (m + 1) := by
          rw [← hst, List.getElem?_append_left (by simp [hlen_R]; omega),
              List.getElem?_append_right (by omega)]
          have : s.length + 2 * L + 1 - s.length = 2 * L + 1 := by omega
          rw [this, List.getElem?_append_right (by simp [hlen_R])]
          simp [hlen_R]
        have i1 := hget s.length (by omega) g1
        have i2 := hget (s.length + 2 * L + 1) (by omega) g2
        unfold isRIdx at i1 i2
        omega
      -- Step 3c: extend by [m + 1] and apply palClosure!
      have hBB1_rich : IsRich (B (m + 1) ++ B m ++ [m + 1]) := by
        apply hBB_rich.append_singleton ([m + 1] ++ R m ++ [m + 1]) (by simp)
        · have hp := isPal_append_reverse [m + 1] (R m) (R_isPal hm)
          simpa [List.append_assoc] using hp
        · refine ⟨A (m + 1) ++ [m + 1, m + 1] ++ B m, ?_⟩
          rw [B_succ hm, A_succ, R_def]; simp [List.append_assoc]
        · exact hno_rRr
      let p := A (m + 1) ++ [m + 1, m + 1] ++ B m
      let s := [m + 1] ++ R m ++ [m + 1]
      have hps_eq : p ++ s = B (m + 1) ++ B m ++ [m + 1] := by
        simp only [p, s, B_succ hm, A_succ, R_def, List.append_assoc]
      have hps_rich : IsRich (p ++ s) := by rw [hps_eq]; exact hBB1_rich
      have hcl := hps_rich.palClosure (by simp [s]) (by
        have hp := isPal_append_reverse [m + 1] (R m) (R_isPal hm)
        simpa [s, List.append_assoc] using hp) (by
        rw [hps_eq, List.dropLast_concat]; exact hno_rRr)
      have hR_eq : p ++ s ++ p.reverse = R (m + 1) := by
        have hApal : (A (m + 1)).reverse = A (m + 1) := A_isPal (by omega)
        have hBpal : (B m).reverse = B m := B_isPal hm
        have hprev : p.reverse = B m ++ [m + 1, m + 1] ++ A (m + 1) := by
          simp only [p, List.reverse_append, hBpal, hApal, List.append_assoc]
          rfl
        rw [hprev]
        simp only [p, s, R_def, B_succ hm, A_succ, List.append_assoc]
      rw [hR_eq] at hcl
      exact hcl
    exact ⟨hB_rich, hR_rich⟩

lemma B_isRich {r : ℕ} (hr : 2 ≤ r) : IsRich (B r) := (B_R_isRich hr).1
lemma R_isRich {r : ℕ} (hr : 2 ≤ r) : IsRich (R r) := (B_R_isRich hr).2

/-- Pure linear arithmetic core of `2^+`-freeness of `R (r + 1)`. -/
private lemma no_overlap_isRIdx {L a p : ℕ} (hL : 8 ≤ L) (hp : 1 ≤ p)
    (hbound : a + 2 * p + 1 ≤ 8 * L + 8)
    (hex : ∃ x, a ≤ x ∧ x < a + 2 * p + 1 ∧ isRIdx L x)
    (hper : ∀ x, a ≤ x → x + p < a + 2 * p + 1 → (isRIdx L x ↔ isRIdx L (x + p))) :
    False := by
  -- First deduce there is a pair (x, x + p) both in isRIdx L
  have hpair : ∃ x, isRIdx L x ∧ isRIdx L (x + p) := by
    rcases hex with ⟨x, hax, hxlt, hxR⟩
    by_cases hxp : x + p < a + 2 * p + 1
    · exact ⟨x, hxR, (hper x hax hxp).mp hxR⟩
    · have hsub : a ≤ x - p := by omega
      have hadd : x - p + p = x := by omega
      exact ⟨x - p, (hper (x - p) hsub (by omega)).mpr (hadd.symm ▸ hxR), hadd.symm ▸ hxR⟩
  -- Helper: test a single witness x where isRIdx L x and isRIdx L (x + p) differ
  have check_witness : ∀ x, a ≤ x → x + p < a + 2 * p + 1 →
      ¬ (isRIdx L x ↔ isRIdx L (x + p)) → False := fun x h1 h2 hne => hne (hper x h1 h2)
  rcases hpair with ⟨x₀, hx1, hx2⟩
  -- Deduce the finite set of possible values of p ≤ 4L + 3
  have hp_cases : p = 1 ∨ p = L + 1 ∨ p = L + 2 ∨ p = 2 * L + 1 ∨
      p = 2 * L + 3 ∨ p = 3 * L + 2 ∨ p = 3 * L + 3 ∨ p = 4 * L + 3 := by
    unfold isRIdx at hx1 hx2
    omega
  rcases hp_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- p = 1: any r in [a, a+2]
    rcases hex with ⟨x, hax, hxlt, hxR⟩
    unfold isRIdx at hxR
    rcases hxR with hx | hx | hx | hx | hx | hx | hx | hx
    · by_cases h : L + 1 < a + 3
      · exact check_witness L (by omega) h (by unfold isRIdx; omega)
      · exact check_witness (L - 1) (by omega) (by omega) (by unfold isRIdx; omega)
    · by_cases h : a = 2 * L + 1
      · exact check_witness (2 * L + 2) (by omega) (by omega) (by unfold isRIdx; omega)
      · exact check_witness (2 * L) (by omega) (by omega) (by unfold isRIdx; omega)
    · by_cases h : a ≤ 2 * L
      · exact check_witness (2 * L) (by omega) (by omega) (by unfold isRIdx; omega)
      · exact check_witness (2 * L + 2) (by omega) (by omega) (by unfold isRIdx; omega)
    · by_cases h : 3 * L + 4 < a + 3
      · exact check_witness (3 * L + 3) (by omega) h (by unfold isRIdx; omega)
      · exact check_witness (3 * L + 2) (by omega) (by omega) (by unfold isRIdx; omega)
    · by_cases h : 5 * L + 5 < a + 3
      · exact check_witness (5 * L + 4) (by omega) h (by unfold isRIdx; omega)
      · exact check_witness (5 * L + 3) (by omega) (by omega) (by unfold isRIdx; omega)
    · by_cases h : a = 6 * L + 5
      · exact check_witness (6 * L + 6) (by omega) (by omega) (by unfold isRIdx; omega)
      · exact check_witness (6 * L + 4) (by omega) (by omega) (by unfold isRIdx; omega)
    · by_cases h : a ≤ 6 * L + 4
      · exact check_witness (6 * L + 4) (by omega) (by omega) (by unfold isRIdx; omega)
      · exact check_witness (6 * L + 6) (by omega) (by omega) (by unfold isRIdx; omega)
    · by_cases h : 7 * L + 8 < a + 3
      · exact check_witness (7 * L + 7) (by omega) h (by unfold isRIdx; omega)
      · exact check_witness (7 * L + 6) (by omega) (by omega) (by unfold isRIdx; omega)
  · -- p = L + 1 (window length 2L + 3, a ≤ 6L + 5)
    by_cases h1 : a ≤ L + 1
    · exact check_witness (L + 1) h1 (by omega) (by unfold isRIdx; omega)
    · by_cases h2 : a ≤ 2 * L + 1
      · exact check_witness (2 * L + 1) h2 (by omega) (by unfold isRIdx; omega)
      · by_cases h3 : a ≤ 3 * L + 3
        · exact check_witness (3 * L + 3) h3 (by omega) (by unfold isRIdx; omega)
        · by_cases h4 : a ≤ 4 * L + 3
          · exact check_witness (4 * L + 3) h4 (by omega) (by unfold isRIdx; omega)
          · by_cases h5 : a ≤ 5 * L + 5
            · exact check_witness (5 * L + 5) h5 (by omega) (by unfold isRIdx; omega)
            · exact check_witness (6 * L + 5) (by omega) (by omega) (by unfold isRIdx; omega)
  · -- p = L + 2 (window length 2L + 5, a ≤ 6L + 3)
    by_cases h1 : a ≤ L - 1
    · exact check_witness (L - 1) h1 (by omega) (by unfold isRIdx; omega)
    · by_cases h2 : a ≤ 2 * L + 2
      · exact check_witness (2 * L + 2) h2 (by omega) (by unfold isRIdx; omega)
      · by_cases h3 : a ≤ 3 * L + 3
        · exact check_witness (3 * L + 3) h3 (by omega) (by unfold isRIdx; omega)
        · by_cases h4 : a ≤ 4 * L + 2
          · exact check_witness (4 * L + 2) h4 (by omega) (by unfold isRIdx; omega)
          · by_cases h5 : a ≤ 5 * L + 3
            · exact check_witness (5 * L + 3) h5 (by omega) (by unfold isRIdx; omega)
            · exact check_witness (6 * L + 6) (by omega) (by omega) (by unfold isRIdx; omega)
  · -- p = 2 * L + 1 (window length 4L + 3, a ≤ 4L + 5)
    by_cases h0 : a = 0
    · exact check_witness L (by omega) (by omega) (by unfold isRIdx; omega)
    · by_cases h1 : a ≤ 2 * L + 2
      · exact check_witness (2 * L + 2) h1 (by omega) (by unfold isRIdx; omega)
      · by_cases h2 : a ≤ 4 * L + 4
        · exact check_witness (4 * L + 4) h2 (by omega) (by unfold isRIdx; omega)
        · exact check_witness (5 * L + 4) (by omega) (by omega) (by unfold isRIdx; omega)
  · -- p = 2 * L + 3 (window length 4L + 7, a ≤ 4L + 1)
    by_cases h1 : a ≤ 2 * L + 1
    · exact check_witness (2 * L + 1) h1 (by omega) (by unfold isRIdx; omega)
    · by_cases h2 : a ≤ 3 * L + 3
      · exact check_witness (3 * L + 3) h2 (by omega) (by unfold isRIdx; omega)
      · exact check_witness (4 * L + 2) (by omega) (by omega) (by unfold isRIdx; omega)
  · -- p = 3 * L + 2 (window length 6L + 5, so a ≤ 2L + 3)
    by_cases h1 : a ≤ 2 * L + 1
    · exact check_witness (2 * L + 1) (by omega) (by omega) (by unfold isRIdx; omega)
    · exact check_witness (3 * L + 4) (by omega) (by omega) (by unfold isRIdx; omega)
  · -- p = 3 * L + 3 (window length 6L + 7, so a ≤ 2L + 1)
    exact check_witness (2 * L + 2) (by omega) (by omega) (by unfold isRIdx; omega)
  · -- p = 4 * L + 3 (window length 8L + 7, so a ≤ 1)
    exact check_witness (2 * L + 1) (by omega) (by omega) (by unfold isRIdx; omega)

/-- **Lemma 1 (`2^+`-freeness):** `R r` is strictly `2^+`-free for all `r ≥ 2`. -/
theorem R_overlapFree {r : ℕ} (hr : 2 ≤ r) : OverlapFree (R r) := by
  induction r, hr using Nat.le_induction with
  | base => exact R_two_overlapFree
  | succ m hm ih =>
    intro u hu p ⟨hp0, hper⟩
    by_contra hgt
    push Not at hgt
    by_cases hmem : m + 1 ∈ u
    · rcases hu with ⟨pre, suf, hps⟩
      set L := (B m).length
      have hRlen : (R (m + 1)).length = 8 * L + 8 := by
        rw [R_def, List.length_append, B_succ hm, A_succ]; simp [L]; omega
      have hbound : pre.length + 2 * p + 1 ≤ 8 * L + 8 := by
        have := congrArg List.length hps
        simp only [List.length_append] at this
        omega
      have hex : ∃ x, pre.length ≤ x ∧ x < pre.length + 2 * p + 1 ∧ isRIdx L x := by
        -- m + 1 ∈ u; pick index in u, shift into first 2p + 1 positions if needed
        rw [List.mem_iff_getElem] at hmem
        rcases hmem with ⟨k, hk, hget⟩
        -- Reduce k modulo p into [0, 2p]
        have hex_small : ∃ j, j < 2 * p + 1 ∧ u[j]? = some (m + 1) := by
          have hmod : k % p < p := Nat.mod_lt k hp0
          refine ⟨k % p, by omega, ?_⟩
          have hstep : ∀ q (hq : q * p + k % p < u.length),
              u[k % p]'(by omega) = u[q * p + k % p]'hq := by
            intro q
            induction q with
            | zero => intro _; simp
            | succ q ihq =>
              intro hq
              have hq' : q * p + k % p < u.length := by
                have : (q + 1) * p = q * p + p := Nat.succ_mul q p
                omega
              rw [ihq hq']
              have hper' := hper (q * p + k % p) (by
                have : (q + 1) * p = q * p + p := Nat.succ_mul q p
                omega)
              have hidx : q * p + k % p + p = (q + 1) * p + k % p := by
                rw [Nat.succ_mul]; omega
              simpa [hidx] using hper'
          have hdiv : (k / p) * p + k % p = k := by
            rw [Nat.mul_comm]; exact Nat.div_add_mod k p
          have h1 := hstep (k / p) (by omega)
          rw [List.getElem?_eq_getElem (by omega)]
          congr 1
          simpa [hdiv, hget] using h1
        rcases hex_small with ⟨j, hj, hju⟩
        refine ⟨pre.length + j, by omega, by omega, ?_⟩
        have hlt : pre.length + j < (R (m + 1)).length := by omega
        rw [← R_succ_getElem?_eq_iff hm hlt]
        have hgetR : (R (m + 1))[pre.length + j]? = u[j]? := by
          rw [← hps, List.getElem?_append_left (by simp; omega),
              List.getElem?_append_right (Nat.le_add_right _ _)]
          simp only [Nat.add_sub_cancel_left]
        rw [hgetR, hju]
      have hper' : ∀ x, pre.length ≤ x → x + p < pre.length + 2 * p + 1 →
          (isRIdx L x ↔ isRIdx L (x + p)) := by
        intro x h1 h2
        have hx1 : x < (R (m + 1)).length := by omega
        have hx2 : x + p < (R (m + 1)).length := by omega
        rw [← R_succ_getElem?_eq_iff hm hx1, ← R_succ_getElem?_eq_iff hm hx2]
        have g1 : (R (m + 1))[x]? = some (u[x - pre.length]'(by omega)) := by
          rw [← hps, List.getElem?_append_left (by simp; omega),
              List.getElem?_append_right h1, List.getElem?_eq_getElem (by omega)]
        have g2 : (R (m + 1))[x + p]? = some (u[x - pre.length + p]'(by omega)) := by
          rw [← hps, List.getElem?_append_left (by simp; omega),
              List.getElem?_append_right (by omega), List.getElem?_eq_getElem (by omega)]
          congr 2; omega
        rw [g1, g2, hper (x - pre.length) (by omega)]
      exact no_overlap_isRIdx (B_length_ge_eight hm) hp0 hbound hex hper'
    · -- m + 1 ∉ u: u lies inside a copy of B m or R m, contradicting ih
      rw [R_succ_expand hm] at hu
      have hB_in_R : B m <:+: R m := ⟨[], B m, by simp [R_def]⟩
      have hR_not : ¬ (u <:+: R m) := fun h => by
        have := ih u h p ⟨hp0, hper⟩; omega
      have hB_not : ¬ (u <:+: B m) := fun h => hR_not (h.trans hB_in_R)
      -- Split R (m + 1) across the 8 occurrences of (m + 1)
      have hsplit : u <:+: (B m ++ [m + 1] ++ B m ++ [m + 1] ++ [m + 1] ++ B m ++ [m + 1] ++
          R m ++ [m + 1] ++ B m ++ [m + 1] ++ [m + 1] ++ B m) ++ [m + 1] ++ B m := by
        simpa [R_def, List.append_assoc] using hu
      rcases infix_of_not_mem_sep hmem hsplit with h1 | hB
      · rcases infix_of_not_mem_sep hmem (by simpa [List.append_assoc] using h1 :
            u <:+: (B m ++ [m + 1] ++ B m ++ [m + 1] ++ [m + 1] ++ B m ++ [m + 1] ++
              R m ++ [m + 1] ++ B m ++ [m + 1]) ++ [m + 1] ++ B m) with h2 | hB
        · rcases infix_of_not_mem_sep hmem (by simpa [List.append_assoc] using h2 :
              u <:+: (B m ++ [m + 1] ++ B m ++ [m + 1] ++ [m + 1] ++ B m ++ [m + 1] ++
                R m ++ [m + 1] ++ B m) ++ [m + 1] ++ []) with h3 | hnil
          · rcases infix_of_not_mem_sep hmem (by simpa [List.append_assoc] using h3 :
                u <:+: (B m ++ [m + 1] ++ B m ++ [m + 1] ++ [m + 1] ++ B m ++ [m + 1] ++
                  R m) ++ [m + 1] ++ B m) with h4 | hB
            · rcases infix_of_not_mem_sep hmem (by simpa [List.append_assoc] using h4 :
                  u <:+: (B m ++ [m + 1] ++ B m ++ [m + 1] ++ [m + 1] ++ B m) ++
                    [m + 1] ++ R m) with h5 | hR
              · rcases infix_of_not_mem_sep hmem (by simpa [List.append_assoc] using h5 :
                    u <:+: (B m ++ [m + 1] ++ B m ++ [m + 1]) ++ [m + 1] ++ B m) with h6 | hB
                · rcases infix_of_not_mem_sep hmem (by simpa [List.append_assoc] using h6 :
                      u <:+: (B m ++ [m + 1] ++ B m) ++ [m + 1] ++ []) with h7 | hnil
                  · rcases infix_of_not_mem_sep hmem h7 with hB1 | hB2
                    · exact hB_not hB1
                    · exact hB_not hB2
                  · rw [List.infix_nil.mp hnil] at hgt; simp at hgt
                · exact hB_not hB
              · exact hR_not hR
            · exact hB_not hB
          · rw [List.infix_nil.mp hnil] at hgt; simp at hgt
        · exact hB_not hB
      · exact hB_not hB

/-! ### Exact `2r` Palindromic Prefixes `P r j` of `R r` -/

/-- The `2r` nonempty palindromic prefixes of `R r` (`0 ≤ j < 2r`):
    `[1], [1,2,1], B 2, A 3, B 3, ..., A r, B r, R r`. -/
def P (r j : ℕ) : List ℕ :=
  if j = 0 then [1]
  else if j = 1 then [1, 2, 1]
  else if j = 2 * r - 1 then R r
  else if j % 2 = 0 then B (j / 2 + 1)
  else A (j / 2 + 2)

lemma P_zero (r : ℕ) : P r 0 = [1] := by simp [P]

lemma P_one {r : ℕ} (hr : 2 ≤ r) : P r 1 = [1, 2, 1] := by simp [P]

lemma P_last {r : ℕ} (hr : 2 ≤ r) : P r (2 * r - 1) = R r := by
  have h1 : 2 * r - 1 ≠ 0 := by omega
  have h2 : 2 * r - 1 ≠ 1 := by omega
  simp [P, h1, h2]

lemma P_penult {r : ℕ} (hr : 2 ≤ r) : P r (2 * r - 2) = B r := by
  have h1 : 2 * r - 2 ≠ 0 := by omega
  have h2 : 2 * r - 2 ≠ 1 := by omega
  have h3 : 2 * r - 2 ≠ 2 * r - 1 := by omega
  have h4 : (2 * r - 2) % 2 = 0 := by omega
  have h5 : (2 * r - 2) / 2 + 1 = r := by omega
  simp [P, h1, h2, h3, h4, h5]

lemma P_isPal {r j : ℕ} (hr : 2 ≤ r) (hj : j < 2 * r) : IsPal (P r j) := by
  unfold P
  split_ifs with h0 h1 hlast heven
  · decide
  · decide
  · exact R_isPal hr
  · exact B_isPal (by omega)
  · exact A_isPal (by omega)

lemma P_prefix_succ {r j : ℕ} (hr : 2 ≤ r) (hj : j + 1 < 2 * r) :
    P r j <+: P r (j + 1) := by
  by_cases h0 : j = 0
  · subst h0; rw [P_zero, P_one hr]; exact ⟨[2, 1], rfl⟩
  · by_cases h1 : j = 1
    · subst h1
      rw [P_one hr]
      have h2 : P r 2 = B 2 := by
        unfold P
        have : 2 ≠ 2 * r - 1 := by omega
        simp [this]
      rw [h2, B_two]
      exact ⟨[2, 2, 1, 2, 1], rfl⟩
    · by_cases hlast : j + 1 = 2 * r - 1
      · have hj_eq : j = 2 * r - 2 := by omega
        rw [hlast, hj_eq, P_penult hr, P_last hr, R_def]
        exact ⟨B r, rfl⟩
      · by_cases heven : j % 2 = 0
        · have hj1_odd : (j + 1) % 2 ≠ 0 := by omega
          have hdiv : (j + 1) / 2 + 2 = (j / 2 + 1) + 1 := by omega
          have hPj : P r j = B (j / 2 + 1) := by
            unfold P
            rw [if_neg h0, if_neg h1, if_neg (by omega), if_pos heven]
          have hPj1 : P r (j + 1) = A ((j / 2 + 1) + 1) := by
            unfold P
            rw [if_neg (by omega), if_neg (by omega), if_neg hlast, if_neg hj1_odd, hdiv]
          rw [hPj, hPj1, A_succ]
          exact ⟨[j / 2 + 2] ++ B (j / 2 + 1), by simp [List.append_assoc]⟩
        · have hj1_even : (j + 1) % 2 = 0 := by omega
          have hdiv : (j + 1) / 2 + 1 = j / 2 + 2 := by omega
          have hPj : P r j = A (j / 2 + 2) := by
            unfold P
            rw [if_neg h0, if_neg h1, if_neg (by omega), if_neg heven]
          have hPj1 : P r (j + 1) = B (j / 2 + 2) := by
            unfold P
            rw [if_neg (by omega), if_neg (by omega), if_neg hlast, if_pos hj1_even, hdiv]
          rw [hPj, hPj1]
          have hge : 2 ≤ j / 2 + 1 := by omega
          have hrew : j / 2 + 2 = (j / 2 + 1) + 1 := by omega
          rw [hrew, B_succ hge]
          exact ⟨[j / 2 + 2, j / 2 + 2] ++ A (j / 2 + 2), by simp [List.append_assoc]⟩

lemma P_length_lt_succ {r j : ℕ} (hr : 2 ≤ r) (hj : j + 1 < 2 * r) :
    (P r j).length < (P r (j + 1)).length := by
  by_cases h0 : j = 0
  · subst h0; rw [P_zero, P_one hr]; decide
  · by_cases h1 : j = 1
    · subst h1
      rw [P_one hr]
      have h2 : P r 2 = B 2 := by unfold P; simp [show 2 ≠ 2 * r - 1 by omega]
      rw [h2, B_two]; decide
    · by_cases hlast : j + 1 = 2 * r - 1
      · have hj_eq : j = 2 * r - 2 := by omega
        rw [hlast, hj_eq, P_penult hr, P_last hr, R_def, List.length_append]
        have := B_length_ge_eight hr; omega
      · by_cases heven : j % 2 = 0
        · have hPj : P r j = B (j / 2 + 1) := by
            unfold P; rw [ite_eq_right_iff.mpr (fun h => absurd h h0),
              ite_eq_right_iff.mpr (fun h => absurd h h1),
              ite_eq_right_iff.mpr (fun h => by omega),
              ite_eq_left_iff.mpr (fun h => absurd heven h)]
          have hPj1 : P r (j + 1) = A ((j / 2 + 1) + 1) := by
            unfold P
            rw [ite_eq_right_iff.mpr (fun h => by omega),
                ite_eq_right_iff.mpr (fun h => by omega),
                ite_eq_right_iff.mpr (fun h => absurd h hlast),
                ite_eq_right_iff.mpr (fun h => by omega),
                show (j + 1) / 2 + 2 = (j / 2 + 1) + 1 by omega]
          rw [hPj, hPj1, A_succ]; simp
        · have hPj : P r j = A (j / 2 + 2) := by
            unfold P; rw [ite_eq_right_iff.mpr (fun h => absurd h h0),
              ite_eq_right_iff.mpr (fun h => absurd h h1),
              ite_eq_right_iff.mpr (fun h => by omega),
              ite_eq_right_iff.mpr (fun h => absurd h heven)]
          have hPj1 : P r (j + 1) = B (j / 2 + 2) := by
            unfold P
            rw [ite_eq_right_iff.mpr (fun h => by omega),
                ite_eq_right_iff.mpr (fun h => by omega),
                ite_eq_right_iff.mpr (fun h => absurd h hlast),
                ite_eq_left_iff.mpr (fun h => by omega),
                show (j + 1) / 2 + 1 = j / 2 + 2 by omega]
          rw [hPj, hPj1]
          have hrew : j / 2 + 2 = (j / 2 + 1) + 1 := by omega
          rw [hrew, B_succ (by omega)]; simp

lemma P_length_step_le_two {r j : ℕ} (hr : 2 ≤ r) (hj : j + 1 < 2 * r) :
    (P r (j + 1)).length + 2 ≤ 2 * ((P r j).length + 2) := by
  by_cases h0 : j = 0
  · subst h0; rw [P_zero, P_one hr]; decide
  · by_cases h1 : j = 1
    · subst h1
      rw [P_one hr]
      have h2 : P r 2 = B 2 := by unfold P; simp [show 2 ≠ 2 * r - 1 by omega]
      rw [h2, B_two]; decide
    · by_cases hlast : j + 1 = 2 * r - 1
      · have hj_eq : j = 2 * r - 2 := by omega
        rw [hlast, hj_eq, P_penult hr, P_last hr, R_def, List.length_append]; omega
      · by_cases heven : j % 2 = 0
        · have hPj : P r j = B (j / 2 + 1) := by
            unfold P; rw [if_neg h0, if_neg h1, if_neg (by omega), if_pos heven]
          have hPj1 : P r (j + 1) = A ((j / 2 + 1) + 1) := by
            unfold P
            rw [if_neg (by omega), if_neg (by omega), if_neg hlast,
                if_neg (by omega), show (j + 1) / 2 + 2 = (j / 2 + 1) + 1 by omega]
          rw [hPj, hPj1, A_succ]; simp; omega
        · have hPj : P r j = A (j / 2 + 2) := by
            unfold P; rw [if_neg h0, if_neg h1, if_neg (by omega), if_neg heven]
          have hPj1 : P r (j + 1) = B (j / 2 + 2) := by
            unfold P
            rw [if_neg (by omega), if_neg (by omega), if_neg hlast,
                if_pos (by omega), show (j + 1) / 2 + 1 = j / 2 + 2 by omega]
          rw [hPj, hPj1]
          have hrew : j / 2 + 2 = (j / 2 + 1) + 1 := by omega
          rw [hrew, B_succ (by omega)]; simp; omega

lemma P_prefix_R {r j : ℕ} (hr : 2 ≤ r) (hj : j < 2 * r) :
    P r j <+: R r := by
  have hstep : ∀ d, j + d < 2 * r → P r j <+: P r (j + d) := by
    intro d
    induction d with
    | zero => intro _; exact List.prefix_refl _
    | succ d ih =>
      intro hd
      exact (ih (by omega)).trans (P_prefix_succ hr (by omega))
  have h := hstep (2 * r - 1 - j) (by omega)
  have heq : j + (2 * r - 1 - j) = 2 * r - 1 := by omega
  rw [heq, P_last hr] at h
  exact h

lemma P_mem_bounds {r j : ℕ} (hr : 2 ≤ r) (hj : j < 2 * r) {c : ℕ} (hc : c ∈ P r j) :
    1 ≤ c ∧ c ≤ r :=
  R_mem_bounds hr ((P_prefix_R hr hj).subset hc)

lemma P_length_pos {r j : ℕ} (hr : 2 ≤ r) (hj : j < 2 * r) :
    0 < (P r j).length := by
  by_cases h0 : j = 0
  · subst h0; rw [P_zero]; simp
  · have hstep : ∀ d, d < 2 * r → 0 < (P r d).length := by
      intro d
      induction d with
      | zero => intro _; rw [P_zero]; simp
      | succ d ih =>
        intro hd
        have hlt := P_length_lt_succ hr hd
        have := ih (by omega)
        omega
    exact hstep j hj

lemma P_getElem_zero {r j : ℕ} (hr : 2 ≤ r) (hj : j < 2 * r) :
    (P r j)[0]'(P_length_pos hr hj) = 1 := by
  apply getElem_of_getElem?_eq_some
  rcases P_prefix_R hr hj with ⟨t, ht⟩
  have h1 : (R r)[0]? = some 1 := by
    rw [List.getElem?_eq_getElem (by have := R_length_ge_sixteen hr; omega), R_getElem_zero hr]
  rw [← ht, List.getElem?_append_left (P_length_pos hr hj)] at h1
  exact h1

lemma pal_getElem?_symm {α : Type*} {u : List α} (hpal : IsPal u) {i : ℕ} (hi : i < u.length) :
    u[i]? = u[u.length - 1 - i]? := by
  have hrev : u.reverse[u.length - 1 - i]? = u[i]? := by
    rw [List.getElem?_reverse (by omega)]
    congr 1; omega
  rw [hpal] at hrev
  exact hrev.symm

/-- Exact characterization: the nonempty palindromic prefixes of `B r` (resp. `R r`)
    are precisely `P r j` for `j < 2r - 1` (resp. `j < 2r`). -/
theorem pal_prefixes_B_R {r : ℕ} (hr : 2 ≤ r) :
    (∀ u, u ≠ [] → IsPal u → u <+: B r → ∃ j < 2 * r - 1, u = P r j) ∧
    (∀ u, u ≠ [] → IsPal u → u <+: R r → ∃ j < 2 * r, u = P r j) := by
  have hpal_eq : ∀ {w u : List ℕ}, u <+: w → u.length = w.length → u = w := by
    intro w u ⟨t, ht⟩ hlen
    have : t = [] := by
      have := congrArg List.length ht; simp at this
      exact List.eq_nil_of_length_eq_zero (by omega)
    simpa [this] using ht
  have hpal_pref_R : ∀ m (hm : 2 ≤ m),
      (∀ u, u ≠ [] → IsPal u → u <+: B m → ∃ j < 2 * m - 1, u = P m j) →
      (∀ u, u ≠ [] → IsPal u → u <+: R m → ∃ j < 2 * m, u = P m j) := by
    intro m hm hB u hne hpal hpref
    by_cases hle : u.length ≤ (B m).length
    · have huB : u <+: B m := by
        rcases hpref with ⟨t, ht⟩
        have h1 := congrArg (List.take u.length) ht
        rw [List.take_left, R_def, List.take_append_of_le_length hle] at h1
        rw [h1]; exact List.take_prefix _ _
      rcases hB u hne hpal huB with ⟨j, hj, rfl⟩
      exact ⟨j, by omega, rfl⟩
    · -- u.length > (B m).length: use the unique positions of `m` (or direct check for m = 2)
      by_cases hm2 : m = 2
      · subst hm2
        -- Check directly for R 2 (length 16)
        have hlen : u.length ≤ 16 := by
          rcases hpref with ⟨t, ht⟩; have := congrArg List.length ht
          rw [R_def, B_two] at this; simp at this; omega
        have hu_eq : u = (R 2).take u.length := by
          rcases hpref with ⟨t, ht⟩
          have h1 := congrArg (List.take u.length) ht
          rw [List.take_left] at h1; exact h1
        have hB2_len : (B 2).length = 8 := rfl
        have h16 : u.length = 16 := by
          have hk : ∀ k ∈ List.range 17, 8 < k → ((R 2).take k).reverse = (R 2).take k → k = 16 := by
            decide
          exact hk u.length (List.mem_range.mpr (by omega)) (by omega) (hu_eq ▸ hpal)
        refine ⟨3, by omega, ?_⟩
        rw [P_last (by omega)]
        exact hpal_eq hpref (by rw [R_def, B_two]; simp; omega)
      · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        have hm' : 2 ≤ m' := by omega
        set L := (B m').length
        have hBlen : (B (m' + 1)).length = 4 * L + 4 := by
          rw [B_succ hm', A_succ]; simp [L]; omega
        have hRlen : (R (m' + 1)).length = 8 * L + 8 := by
          rw [R_def, List.length_append, hBlen]; omega
        have hule : u.length ≤ 8 * L + 8 := by
          rcases hpref with ⟨t, ht⟩; have := congrArg List.length ht
          rw [List.length_append, hRlen] at this; omega
        -- Since u.length > 4L + 4, u contains indices 2L+1 and 2L+2 (both equal to m'+1)
        -- By palindrome symmetry, u[u.length - 1 - (2L+1)] and u[u.length - 1 - (2L+2)] are m'+1!
        have hget_u : ∀ i, i < u.length → u[i]? = (R (m' + 1))[i]? := by
          intro i hi
          rcases hpref with ⟨t, ht⟩
          rw [← ht, List.getElem?_append_left hi]
        have hmir : ∀ i, i < u.length → (R (m' + 1))[i]? = (R (m' + 1))[u.length - 1 - i]? := by
          intro i hi
          rw [← hget_u i hi, ← hget_u (u.length - 1 - i) (by omega)]
          exact pal_getElem?_symm hpal hi
        have h1 := (R_succ_getElem?_eq_iff hm' (x := u.length - 1 - (2 * L + 1)) (by omega)).mp
          (by rw [← hmir (2 * L + 1) (by omega), R_succ_getElem?_eq_iff hm' (by omega)]; unfold isRIdx; omega)
        have h2 := (R_succ_getElem?_eq_iff hm' (x := u.length - 1 - (2 * L + 2)) (by omega)).mp
          (by rw [← hmir (2 * L + 2) (by omega), R_succ_getElem?_eq_iff hm' (by omega)]; unfold isRIdx; omega)
        have hL8 := B_length_ge_eight hm'
        have hu_full : u.length = 8 * L + 8 := by
          unfold isRIdx at h1 h2; omega
        refine ⟨2 * (m' + 1) - 1, by omega, ?_⟩
        rw [P_last (by omega)]
        exact hpal_eq hpref (by omega)
  induction r, hr using Nat.le_induction with
  | base =>
    have hB2 : ∀ u, u ≠ [] → IsPal u → u <+: B 2 → ∃ j < 3, u = P 2 j := by
      intro u hne hpal hpref
      have hlen : u.length ≤ 8 := by
        rcases hpref with ⟨t, ht⟩; have := congrArg List.length ht
        rw [B_two] at this; simp at this; omega
      have hu_eq : u = (B 2).take u.length := by
        rcases hpref with ⟨t, ht⟩
        have h1 := congrArg (List.take u.length) ht; rw [List.take_left] at h1; exact h1
      have hpos : 0 < u.length := List.length_pos_iff_ne_nil.mpr hne
      have hcases : u.length = 1 ∨ u.length = 3 ∨ u.length = 8 := by
        have hk : ∀ k ∈ List.range 9, 0 < k → ((B 2).take k).reverse = (B 2).take k →
            k = 1 ∨ k = 3 ∨ k = 8 := by decide
        exact hk u.length (List.mem_range.mpr (by omega)) hpos (hu_eq ▸ hpal)
      rcases hcases with h1 | h3 | h8
      · exact ⟨0, by omega, by rw [hu_eq, h1]; rfl⟩
      · exact ⟨1, by omega, by rw [hu_eq, h3]; rfl⟩
      · exact ⟨2, by omega, by rw [hu_eq, h8]; rfl⟩
    exact ⟨hB2, hpal_pref_R 2 (le_refl 2) hB2⟩
  | succ m hm ih =>
    have hBsucc : ∀ u, u ≠ [] → IsPal u → u <+: B (m + 1) → ∃ j < 2 * (m + 1) - 1, u = P (m + 1) j := by
      intro u hne hpal hpref
      set L := (B m).length
      have hBlen : (B (m + 1)).length = 4 * L + 4 := by
        rw [B_succ hm, A_succ]; simp [L]; omega
      have hprefR : u <+: R (m + 1) := hpref.trans ⟨B (m + 1), rfl⟩
      have hule : u.length ≤ 4 * L + 4 := by
        rcases hpref with ⟨t, ht⟩; have := congrArg List.length ht
        rw [List.length_append, hBlen] at this; omega
      have hP_agree : ∀ j, j < 2 * m - 1 → P (m + 1) j = P m j := by
        intro j hj
        unfold P
        have h1 : j ≠ 2 * (m + 1) - 1 := by omega
        have h2 : j ≠ 2 * m - 1 := by omega
        simp [h1, h2]
      by_cases hleL : u.length ≤ L
      · have huBm : u <+: B m := by
          rcases hpref with ⟨t, ht⟩
          have h1 := congrArg (List.take u.length) ht
          rw [List.take_left, B_succ hm, A_succ] at h1
          have h2 : (B m ++ [m + 1] ++ B m ++ [m + 1, m + 1] ++ (B m ++ [m + 1] ++ B m)).take u.length =
              (B m).take u.length := by
            simp only [List.append_assoc]
            rw [List.take_append_of_le_length hleL]
          rw [h2] at h1
          rw [h1]; exact List.take_prefix _ _
        rcases ih.1 u hne hpal huBm with ⟨j, hj, rfl⟩
        exact ⟨j, by omega, (hP_agree j hj).symm⟩
      · -- u.length > L: u contains index L (value m + 1), so u[u.length - 1 - L] = m + 1!
        have hget_u : ∀ i, i < u.length → u[i]? = (R (m + 1))[i]? := by
          intro i hi
          rcases hprefR with ⟨t, ht⟩
          rw [← ht, List.getElem?_append_left hi]
        have hmir : ∀ i, i < u.length → (R (m + 1))[i]? = (R (m + 1))[u.length - 1 - i]? := by
          intro i hi
          rw [← hget_u i hi, ← hget_u (u.length - 1 - i) (by omega)]
          exact pal_getElem?_symm hpal hi
        have hRlen : (R (m + 1)).length = 8 * L + 8 := by
          rw [R_def, List.length_append, hBlen]; omega
        have h1 := (R_succ_getElem?_eq_iff hm (x := u.length - 1 - L) (by omega)).mp
          (by rw [← hmir L (by omega), R_succ_getElem?_eq_iff hm (by omega)]; unfold isRIdx; omega)
        have hlast_ne : ¬ isRIdx L (u.length - 1) := by
          rw [← R_succ_getElem?_eq_iff hm (by omega)]
          have hm0 := hmir 0 (by omega)
          simp only [Nat.sub_zero] at hm0
          rw [← hm0, List.getElem?_eq_getElem (by omega), R_getElem_zero (by omega)]
          intro h; have := Option.some.inj h; omega
        have hcases : u.length = 2 * L + 1 ∨ u.length = 4 * L + 4 := by
          have hL8 := B_length_ge_eight hm
          have h4 : u.length = 2 * L + 1 ∨ u.length = 3 * L + 2 ∨ u.length = 3 * L + 3 ∨ u.length = 4 * L + 4 := by
            unfold isRIdx at h1 hlast_ne; omega
          rcases h4 with h | h | h | h
          · exact Or.inl h
          · exfalso
            have h2 := (R_succ_getElem?_eq_iff hm (x := u.length - 1 - (2 * L + 2)) (by omega)).mp
              (by rw [← hmir (2 * L + 2) (by omega), R_succ_getElem?_eq_iff hm (by omega)]; unfold isRIdx; omega)
            unfold isRIdx at h2; omega
          · exfalso
            have h2 := (R_succ_getElem?_eq_iff hm (x := u.length - 1 - (2 * L + 1)) (by omega)).mp
              (by rw [← hmir (2 * L + 1) (by omega), R_succ_getElem?_eq_iff hm (by omega)]; unfold isRIdx; omega)
            unfold isRIdx at h2; omega
          · exact Or.inr h
        rcases hcases with hA | hB
        · refine ⟨2 * m - 1, by omega, ?_⟩
          have hP_A : P (m + 1) (2 * m - 1) = A (m + 1) := by
            unfold P
            have c1 : 2 * m - 1 ≠ 0 := by omega
            have c2 : 2 * m - 1 ≠ 1 := by omega
            have c3 : 2 * m - 1 ≠ 2 * (m + 1) - 1 := by omega
            have c4 : (2 * m - 1) % 2 ≠ 0 := by omega
            have c5 : (2 * m - 1) / 2 + 2 = m + 1 := by omega
            simp [c1, c2, c3, c4, c5]
          rw [hP_A]
          have hApref : A (m + 1) <+: B (m + 1) := by
            rw [B_succ hm]; exact ⟨[m + 1, m + 1] ++ A (m + 1), by simp [List.append_assoc]⟩
          have hAlen : (A (m + 1)).length = 2 * L + 1 := by rw [A_succ]; simp [L]; omega
          rcases hpref with ⟨t1, ht1⟩
          rcases hApref with ⟨t2, ht2⟩
          have h1 := congrArg (List.take (2 * L + 1)) (ht1.trans ht2.symm)
          rw [← hA, List.take_left, hA, ← hAlen, List.take_left] at h1
          exact h1
        · refine ⟨2 * m, by omega, ?_⟩
          have hP_B : P (m + 1) (2 * m) = B (m + 1) := by
            have := P_penult (r := m + 1) (by omega)
            simpa [show 2 * (m + 1) - 2 = 2 * m by omega] using this
          rw [hP_B]
          exact hpal_eq hpref (by omega)
    exact ⟨hBsucc, hpal_pref_R (m + 1) (by omega) hBsucc⟩

end RichWordsOddDisproof
