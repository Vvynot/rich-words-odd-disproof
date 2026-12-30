module

public import MathProof.RichWords.BaseWords
import Mathlib.Tactic

@[expose] public section

/-!
# Morphism `σ_k`, Block Coding `π_d`, Recursive Words `M r n`, `F r n`, and `w_odd r`

Defines the involution `τ`, recursive words `M r n` and `F r n`, the `(2k+2)`-letter
primitive palindromic morphism `σ_k`, coding `π_d`, the exact identity
`piWord r (sigmaIter ... t [.A]) ++ [0, 0] = F r (k + t)`, and the infinite
`(2r + 1)`-ary word `w_odd r`.
-/

namespace RichWordsOddDisproof

/-! ## Section 4: The Morphism `σ_k`, Coding `π_d`, Words `M r n`, `F r n`, and `w_odd r` -/

/-- Involution `τ` on `ℕ` fixing `0`, swapping `{1..r}` with `{r+1..2r}`, and fixing `> 2r`.
    Defining it globally makes `tau r` an unconditional involution on `ℕ`. -/
def tau (r c : ℕ) : ℕ :=
  if c = 0 then 0 else if c ≤ r then c + r else if c ≤ 2 * r then c - r else c

lemma tau_zero (r : ℕ) : tau r 0 = 0 := by simp [tau]

lemma tau_invol (r c : ℕ) : tau r (tau r c) = c := by
  unfold tau
  split_ifs <;> omega

lemma tau_injective (r : ℕ) : Function.Injective (tau r) :=
  Function.LeftInverse.injective (tau_invol r)

lemma tau_eq_zero_iff (r c : ℕ) : tau r c = 0 ↔ c = 0 := by
  unfold tau
  split_ifs <;> omega

lemma tau_lt {r c : ℕ} (hc : c < 2 * r + 1) : tau r c < 2 * r + 1 := by
  unfold tau
  split_ifs <;> omega

lemma tau_lo_to_hi {r c : ℕ} (h1 : 1 ≤ c) (h2 : c ≤ r) :
    r + 1 ≤ tau r c ∧ tau r c ≤ 2 * r := by
  unfold tau
  split_ifs <;> omega

lemma tau_hi_to_lo {r c : ℕ} (h1 : r + 1 ≤ c) (h2 : c ≤ 2 * r) :
    1 ≤ tau r c ∧ tau r c ≤ r := by
  unfold tau
  split_ifs <;> omega

lemma map_tau_invol (r : ℕ) (w : List ℕ) : (w.map (tau r)).map (tau r) = w := by
  rw [List.map_map]
  have h : tau r ∘ tau r = id := funext (tau_invol r)
  simp [h]

/-- Top single block `P_{2r} = R r ++ [0] ++ R r`. -/
def Ptop (r : ℕ) : List ℕ := R r ++ [0] ++ R r

/-- The `k = 2r + 1` palindromic `P`-blocks (`0 ≤ j < 2r + 1`):
    `P r 0, ..., P r (2r - 1) = R r`, and `Ptop r = R r ++ [0] ++ R r`. -/
def Pext (r j : ℕ) : List ℕ :=
  if j < 2 * r then P r j else Ptop r

/-- Double top block `P_{top2} = P_{2r} ++ [0, 0] ++ P_{2r}`. -/
def Ptop2 (r : ℕ) : List ℕ := Ptop r ++ [0, 0] ++ Ptop r

lemma Pext_lt {r j : ℕ} (hj : j < 2 * r) : Pext r j = P r j := by
  unfold Pext; exact ite_eq_left_iff.mpr (fun h => absurd hj h)

lemma Pext_top (r : ℕ) : Pext r (2 * r) = Ptop r := by
  unfold Pext; exact ite_eq_right_iff.mpr (fun h => by omega)

lemma Ptop_isPal {r : ℕ} (hr : 2 ≤ r) : IsPal (Ptop r) := by
  have h := isPal_append_reverse (R r) [0] (isPal_singleton 0)
  rwa [R_isPal hr] at h

lemma Pext_isPal {r j : ℕ} (hr : 2 ≤ r) : IsPal (Pext r j) := by
  unfold Pext
  split_ifs with h
  · exact P_isPal hr h
  · exact Ptop_isPal hr

lemma Ptop2_isPal {r : ℕ} (hr : 2 ≤ r) : IsPal (Ptop2 r) := by
  have h := isPal_append_reverse (Ptop r) [0, 0] rfl
  rwa [Ptop_isPal hr] at h

lemma Ptop_mem_lt {r c : ℕ} (hr : 2 ≤ r) (hc : c ∈ Ptop r) : c ≤ r := by
  unfold Ptop at hc
  simp only [List.mem_append, List.mem_singleton] at hc
  rcases hc with (h | rfl) | h
  · exact (R_mem_bounds hr h).2
  · omega
  · exact (R_mem_bounds hr h).2

lemma Pext_mem_lt {r j c : ℕ} (hr : 2 ≤ r) (hc : c ∈ Pext r j) : c ≤ r := by
  unfold Pext at hc
  split_ifs at hc with h
  · exact (P_mem_bounds hr h hc).2
  · exact Ptop_mem_lt hr hc

lemma Pext_prefix_succ {r j : ℕ} (hr : 2 ≤ r) (hj : j < 2 * r) :
    Pext r j <+: Pext r (j + 1) := by
  by_cases hlast : j + 1 < 2 * r
  · rw [Pext_lt hj, Pext_lt hlast]
    exact P_prefix_succ hr hlast
  · have hj_eq : j = 2 * r - 1 := by omega
    have hj1 : j + 1 = 2 * r := by omega
    rw [Pext_lt hj, hj1, hj_eq, P_last hr, Pext_top]
    exact ⟨[0] ++ R r, by simp [Ptop, List.append_assoc]⟩

lemma Pext_length_pos {r j : ℕ} (hr : 2 ≤ r) : 0 < (Pext r j).length := by
  unfold Pext
  split_ifs with h
  · exact P_length_pos hr h
  · unfold Ptop; simp

lemma Pext_getElem_zero {r j : ℕ} (hr : 2 ≤ r) :
    (Pext r j)[0]'(Pext_length_pos hr) = 1 := by
  apply getElem_of_getElem?_eq_some
  unfold Pext
  split_ifs with h
  · rw [List.getElem?_eq_getElem (P_length_pos hr h), P_getElem_zero hr h]
  · unfold Ptop
    have hR := R_length_ge_sixteen hr
    rw [List.getElem?_append_left (by simp),
        List.getElem?_append_left (by omega),
        List.getElem?_eq_getElem (by omega),
        R_getElem_zero hr]

/-- Unified recursive sequence `M r n`:
    - `M r j = Pext r j` for `0 ≤ j < 2r + 1`,
    - `M r (2r + 1) = Ptop2 r`,
    - `M r (n + 1) = M r n ++ [0, 0] ++ (M r (n - (2r + 1))).map (tau r) ++ [0, 0] ++ M r n`
      for all `n ≥ 2r + 1`. -/
def M (r : ℕ) : ℕ → List ℕ
  | n =>
    if n < 2 * r + 1 then Pext r n
    else if n = 2 * r + 1 then Ptop2 r
    else
      let prev := M r (n - 1)
      let mid := (M r (n - 1 - (2 * r + 1))).map (tau r)
      prev ++ [0, 0] ++ mid ++ [0, 0] ++ prev
termination_by n => n

/-- `00`-framed recursive word `F r n = [0, 0] ++ M r n ++ [0, 0]`. -/
def F (r n : ℕ) : List ℕ := [0, 0] ++ M r n ++ [0, 0]

/-- Block length `Lval r n = (M r n).length + 2`, satisfying `Lval r (n+1) = 2 * Lval r n + Lval r (n - k)`. -/
def Lval (r n : ℕ) : ℕ := (M r n).length + 2

lemma M_lt_k {r n : ℕ} (hn : n < 2 * r + 1) : M r n = Pext r n := by
  rw [M]; exact ite_eq_left_iff.mpr (fun h => absurd hn h)

lemma M_eq_k (r : ℕ) : M r (2 * r + 1) = Ptop2 r := by
  rw [M]
  rw [ite_eq_right_iff.mpr (fun h => by omega), ite_eq_left_iff.mpr (fun h => absurd rfl h)]

lemma M_succ_ge_k {r n : ℕ} (hn : 2 * r + 1 ≤ n) :
    M r (n + 1) = M r n ++ [0, 0] ++ (M r (n - (2 * r + 1))).map (tau r) ++ [0, 0] ++ M r n := by
  conv_lhs => rw [M]
  rw [ite_eq_right_iff.mpr (fun h => by omega), ite_eq_right_iff.mpr (fun h => by omega)]
  simp

lemma M_isPal {r : ℕ} (hr : 2 ≤ r) (n : ℕ) : IsPal (M r n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h1 : n < 2 * r + 1
    · rw [M_lt_k h1]; exact Pext_isPal hr
    · by_cases h2 : n = 2 * r + 1
      · rw [h2, M_eq_k]; exact Ptop2_isPal hr
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        rw [M_succ_ge_k (by omega)]
        have hp := ih m (by omega)
        have hmid : IsPal ([0, 0] ++ (M r (m - (2 * r + 1))).map (tau r) ++ [0, 0]) := by
          have h := isPal_append_reverse [0, 0] ((M r (m - (2 * r + 1))).map (tau r))
            (isPal_map (tau r) (ih (m - (2 * r + 1)) (by omega)))
          simpa using h
        have h := isPal_append_reverse (M r m)
          ([0, 0] ++ (M r (m - (2 * r + 1))).map (tau r) ++ [0, 0]) hmid
        rw [hp] at h
        simpa [List.append_assoc] using h

lemma F_isPal {r : ℕ} (hr : 2 ≤ r) (n : ℕ) : IsPal (F r n) := by
  have h := isPal_append_reverse [0, 0] (M r n) (M_isPal hr n)
  simpa [F] using h

lemma M_mem_lt {r : ℕ} (hr : 2 ≤ r) (n : ℕ) {c : ℕ} (hc : c ∈ M r n) : c < 2 * r + 1 := by
  induction n using Nat.strong_induction_on generalizing c with
  | ind n ih =>
    by_cases h1 : n < 2 * r + 1
    · rw [M_lt_k h1] at hc
      have := Pext_mem_lt hr hc; omega
    · by_cases h2 : n = 2 * r + 1
      · rw [h2, M_eq_k] at hc
        unfold Ptop2 at hc
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with (h | (rfl | rfl)) | h
        · have := Ptop_mem_lt hr h; omega
        · omega
        · omega
        · have := Ptop_mem_lt hr h; omega
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        rw [M_succ_ge_k (by omega)] at hc
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hc
        rcases hc with ((((h | (rfl | rfl)) | ⟨d, hd, rfl⟩) | (rfl | rfl)) | h)
        · exact ih m (by omega) h
        · omega
        · omega
        · exact tau_lt (ih (m - (2 * r + 1)) (by omega) hd)
        · omega
        · omega
        · exact ih m (by omega) h

lemma M_prefix_succ {r : ℕ} (hr : 2 ≤ r) (n : ℕ) : M r n <+: M r (n + 1) := by
  by_cases h1 : n < 2 * r
  · rw [M_lt_k (by omega), M_lt_k (by omega)]
    exact Pext_prefix_succ hr h1
  · by_cases h2 : n = 2 * r
    · rw [h2, M_lt_k (by omega), Pext_top, M_eq_k]
      exact ⟨[0, 0] ++ Ptop r, by simp [Ptop2, List.append_assoc]⟩
    · rw [M_succ_ge_k (by omega)]
      exact ⟨[0, 0] ++ (M r (n - (2 * r + 1))).map (tau r) ++ [0, 0] ++ M r n,
        by simp [List.append_assoc]⟩

lemma M_prefix_le {r : ℕ} (hr : 2 ≤ r) {a b : ℕ} (hab : a ≤ b) : M r a <+: M r b := by
  induction b, hab using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ m _ ih => exact ih.trans (M_prefix_succ hr m)

lemma M_suffix_le {r : ℕ} (hr : 2 ≤ r) {a b : ℕ} (hab : a ≤ b) : M r a <:+ M r b := by
  rcases M_prefix_le hr hab with ⟨t, ht⟩
  refine ⟨t.reverse, ?_⟩
  have h := congrArg List.reverse ht
  rw [List.reverse_append, M_isPal hr a, M_isPal hr b] at h
  exact h

lemma M_length_pos {r : ℕ} (hr : 2 ≤ r) (n : ℕ) : 0 < (M r n).length := by
  rcases M_prefix_le hr (Nat.zero_le n) with ⟨t, ht⟩
  have h0 : 0 < (M r 0).length := by rw [M_lt_k (by omega)]; exact Pext_length_pos hr
  have := congrArg List.length ht; rw [List.length_append] at this; omega

lemma M_getElem_zero {r : ℕ} (hr : 2 ≤ r) (n : ℕ) :
    (M r n)[0]'(M_length_pos hr n) = 1 := by
  apply getElem_of_getElem?_eq_some
  rcases M_prefix_le hr (Nat.zero_le n) with ⟨t, ht⟩
  rw [← ht, List.getElem?_append_left (M_length_pos hr 0),
      List.getElem?_eq_getElem (M_length_pos hr 0)]
  have h0 : M r 0 = [1] := by rw [M_lt_k (by omega), Pext_lt (by omega), P_zero]
  simp [h0]

lemma M_getElem_last {r : ℕ} (hr : 2 ≤ r) (n : ℕ) :
    (M r n)[(M r n).length - 1]'(by have := M_length_pos hr n; omega) = 1 := by
  apply getElem_of_getElem?_eq_some
  have hsym := pal_getElem?_symm (M_isPal hr n) (M_length_pos hr n)
  simp only [Nat.sub_zero] at hsym
  rw [← hsym, List.getElem?_eq_getElem (M_length_pos hr n), M_getElem_zero hr n]

lemma Lval_zero {r : ℕ} (hr : 2 ≤ r) : Lval r 0 = 3 := by
  unfold Lval
  rw [M_lt_k (by omega), Pext_lt (by omega), P_zero]
  rfl

lemma Lval_top {r : ℕ} (hr : 2 ≤ r) : Lval r (2 * r) = 2 * (R r).length + 3 := by
  unfold Lval
  rw [M_lt_k (by omega), Pext_top]
  unfold Ptop; simp; omega

lemma Lval_k (r : ℕ) : Lval r (2 * r + 1) = 4 * (R r).length + 6 := by
  unfold Lval
  rw [M_eq_k]
  unfold Ptop2 Ptop; simp; omega

lemma Lval_succ_ge_k {r n : ℕ} (hn : 2 * r + 1 ≤ n) :
    Lval r (n + 1) = 2 * Lval r n + Lval r (n - (2 * r + 1)) := by
  unfold Lval
  rw [M_succ_ge_k hn]
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_map]
  omega

lemma Lval_le_three_mul_pow {r j : ℕ} (hr : 2 ≤ r) (hj : j ≤ 2 * r + 1) :
    Lval r j ≤ 3 * 2 ^ j := by
  induction j with
  | zero => rw [Lval_zero hr]; norm_num
  | succ m ih =>
    have ihm := ih (by omega)
    rw [pow_succ]
    by_cases h1 : m + 1 < 2 * r
    · have hstep := P_length_step_le_two hr h1
      have hm : Lval r m = (P r m).length + 2 := by
        unfold Lval; rw [M_lt_k (by omega), Pext_lt (by omega)]
      have hm1 : Lval r (m + 1) = (P r (m + 1)).length + 2 := by
        unfold Lval; rw [M_lt_k (by omega), Pext_lt h1]
      omega
    · by_cases h2 : m + 1 = 2 * r
      · have hm : m = 2 * r - 1 := by omega
        have hLm : Lval r m = (R r).length + 2 := by
          unfold Lval; rw [M_lt_k (by omega), Pext_lt (by omega), hm, P_last hr]
        rw [h2, Lval_top hr]
        nlinarith
      · have h3 : m + 1 = 2 * r + 1 := by omega
        have hm : m = 2 * r := by omega
        rw [h3, Lval_k]
        rw [hm, Lval_top hr] at ihm
        rw [hm]
        nlinarith

lemma Lval_ge_pow_mul {r n : ℕ} (hn : 2 * r + 1 ≤ n) (d : ℕ) :
    2 ^ d * Lval r n ≤ Lval r (n + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep := Lval_succ_ge_k (r := r) (n := n + d) (by omega)
    rw [show n + (d + 1) = (n + d) + 1 by omega, hstep, pow_succ]
    nlinarith

lemma Lval_shift_k_ge_16 {r : ℕ} (hr : 2 ≤ r) (n : ℕ) :
    16 * Lval r n ≤ Lval r (n + (2 * r + 1)) := by
  by_cases hn : n ≤ 2 * r + 1
  · have h1 := Lval_le_three_mul_pow hr hn
    have h2 := Lval_ge_pow_mul (r := r) (n := 2 * r + 1) (le_refl _) n
    rw [Nat.add_comm (2 * r + 1) n] at h2
    have hLk : 70 ≤ Lval r (2 * r + 1) := by
      rw [Lval_k]; have := R_length_ge_sixteen hr; omega
    have h3 : 48 * 2 ^ n ≤ 2 ^ n * Lval r (2 * r + 1) := by
      have : 48 ≤ Lval r (2 * r + 1) := by omega
      calc 48 * 2 ^ n = 2 ^ n * 48 := Nat.mul_comm _ _
        _ ≤ 2 ^ n * Lval r (2 * r + 1) := Nat.mul_le_mul_left _ this
    nlinarith
  · have h2 := Lval_ge_pow_mul (r := r) (n := n) (by omega) (2 * r + 1)
    have hpow : 32 ≤ 2 ^ (2 * r + 1) := by
      calc 32 = 2 ^ 5 := by norm_num
        _ ≤ 2 ^ (2 * r + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hmul : 16 * Lval r n ≤ 2 ^ (2 * r + 1) * Lval r n :=
      Nat.mul_le_mul_right _ (by omega)
    omega

lemma M_length_ge_id {r : ℕ} (hr : 2 ≤ r) (n : ℕ) : n + 1 ≤ (M r (2 * r + 1 + n)).length := by
  have h1 := Lval_ge_pow_mul (r := r) (n := 2 * r + 1) (le_refl _) n
  have hLk : 70 ≤ Lval r (2 * r + 1) := by
    rw [Lval_k]; have := R_length_ge_sixteen hr; omega
  have h2n : ∀ m, m + 1 ≤ 2 ^ m := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
      have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
      rw [pow_succ]; omega
  have hmul : (n + 1) * 70 ≤ 2 ^ n * Lval r (2 * r + 1) :=
    Nat.mul_le_mul (h2n n) hLk
  unfold Lval at h1 hLk hmul
  nlinarith

/-! ### The `(2k + 2)`-Letter Primitive Palindromic Morphism `σ_k` and Coding `π_d` -/

/-- Symbolic alphabet `𝒜_k = {A, B, β_0, ..., β_{k-1}, α_0, ..., α_{k-1}}`. -/
inductive Sym (k : ℕ) where
  | A : Sym k
  | B : Sym k
  | beta : Fin k → Sym k
  | alpha : Fin k → Sym k
  deriving DecidableEq

/-- Symbolic `τ`-involution swapping `A ↔ B` and `β_j ↔ α_j`. -/
def flipSym {k : ℕ} : Sym k → Sym k
  | .A => .B
  | .B => .A
  | .beta j => .alpha j
  | .alpha j => .beta j

lemma flipSym_invol {k : ℕ} (x : Sym k) : flipSym (flipSym x) = x := by
  cases x <;> rfl

/-- Side tag: `false` for `P`-side (`A, α_j`), `true` for `Q`-side (`B, β_j`). -/
def sideSym {k : ℕ} : Sym k → Bool
  | .A => false
  | .alpha _ => false
  | .B => true
  | .beta _ => true

lemma sideSym_flip {k : ℕ} (x : Sym k) : sideSym (flipSym x) = !sideSym x := by
  cases x <;> rfl

/-- Primitive palindromic morphism `σ_k` on `Sym k` (`k ≥ 1`). -/
def sigma (k : ℕ) (hk : 1 ≤ k) : Sym k → List (Sym k)
  | .A => [.A, .beta ⟨0, hk⟩, .A]
  | .B => [.B, .alpha ⟨0, hk⟩, .B]
  | .beta j => if h : j.val + 1 < k then [.beta ⟨j.val + 1, h⟩] else [.B]
  | .alpha j => if h : j.val + 1 < k then [.alpha ⟨j.val + 1, h⟩] else [.A]

def sigmaList (k : ℕ) (hk : 1 ≤ k) (w : List (Sym k)) : List (Sym k) :=
  w.flatMap (sigma k hk)

def sigmaIter (k : ℕ) (hk : 1 ≤ k) : ℕ → List (Sym k) → List (Sym k)
  | 0, w => w
  | t + 1, w => sigmaList k hk (sigmaIter k hk t w)

lemma sigmaList_append (k : ℕ) (hk : 1 ≤ k) (u v : List (Sym k)) :
    sigmaList k hk (u ++ v) = sigmaList k hk u ++ sigmaList k hk v :=
  List.flatMap_append

lemma sigmaIter_append (k : ℕ) (hk : 1 ≤ k) (t : ℕ) (u v : List (Sym k)) :
    sigmaIter k hk t (u ++ v) = sigmaIter k hk t u ++ sigmaIter k hk t v := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [sigmaIter, ih, sigmaList_append]

lemma sigmaIter_add (k : ℕ) (hk : 1 ≤ k) (a b : ℕ) (w : List (Sym k)) :
    sigmaIter k hk (a + b) w = sigmaIter k hk a (sigmaIter k hk b w) := by
  induction a with
  | zero => simp [sigmaIter]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [sigmaIter, ih]

lemma sigma_flip (k : ℕ) (hk : 1 ≤ k) (x : Sym k) :
    sigma k hk (flipSym x) = (sigma k hk x).map flipSym := by
  cases x with
  | A => rfl
  | B => rfl
  | beta j =>
    simp only [flipSym, sigma]
    split_ifs <;> rfl
  | alpha j =>
    simp only [flipSym, sigma]
    split_ifs <;> rfl

lemma sigmaList_map_flip (k : ℕ) (hk : 1 ≤ k) (w : List (Sym k)) :
    sigmaList k hk (w.map flipSym) = (sigmaList k hk w).map flipSym := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, sigmaList, List.flatMap_cons, List.map_append, sigma_flip]
    exact congrArg _ ih

lemma sigmaIter_map_flip (k : ℕ) (hk : 1 ≤ k) (t : ℕ) (w : List (Sym k)) :
    sigmaIter k hk t (w.map flipSym) = (sigmaIter k hk t w).map flipSym := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [sigmaIter, ih, sigmaList_map_flip]

/-- Class-`𝒫` coding `π_d : Sym (2r + 1) → List ℕ`. -/
def piBlock (r : ℕ) : Sym (2 * r + 1) → List ℕ
  | .A => [0, 0] ++ Ptop2 r
  | .B => [0, 0] ++ (Ptop2 r).map (tau r)
  | .beta j => [0, 0] ++ (Pext r j.val).map (tau r)
  | .alpha j => [0, 0] ++ Pext r j.val

def piWord (r : ℕ) (w : List (Sym (2 * r + 1))) : List ℕ :=
  w.flatMap (piBlock r)

lemma piWord_append (r : ℕ) (u v : List (Sym (2 * r + 1))) :
    piWord r (u ++ v) = piWord r u ++ piWord r v :=
  List.flatMap_append

lemma piBlock_flip (r : ℕ) (x : Sym (2 * r + 1)) :
    piBlock r (flipSym x) = (piBlock r x).map (tau r) := by
  cases x with
  | A => simp [flipSym, piBlock, tau_zero]
  | B => simp [flipSym, piBlock, tau_zero, List.map_map, Function.comp_def, tau_invol]
  | beta j => simp [flipSym, piBlock, tau_zero, List.map_map, Function.comp_def, tau_invol]
  | alpha j => simp [flipSym, piBlock, tau_zero]

lemma piWord_map_flip (r : ℕ) (w : List (Sym (2 * r + 1))) :
    piWord r (w.map flipSym) = (piWord r w).map (tau r) := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, piWord, List.flatMap_cons, List.map_append, piBlock_flip]
    exact congrArg _ ih

lemma sigmaIter_beta0_lt (k : ℕ) (hk : 1 ≤ k) {t : ℕ} (ht : t < k) :
    sigmaIter k hk t [.beta ⟨0, hk⟩] = [.beta ⟨t, ht⟩] := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [sigmaIter, ih (by omega)]
    simp only [sigmaList, List.flatMap_cons, List.flatMap_nil, List.append_nil, sigma]
    rw [dif_pos ht]

lemma sigmaIter_beta0_eq_k (k : ℕ) (hk : 1 ≤ k) :
    sigmaIter k hk k [.beta ⟨0, hk⟩] = [.B] := by
  have hstep : sigmaIter k hk ((k - 1) + 1) [.beta ⟨0, hk⟩] = [.B] := by
    rw [sigmaIter, sigmaIter_beta0_lt k hk (by omega)]
    simp only [sigmaList, List.flatMap_cons, List.flatMap_nil, List.append_nil, sigma]
    rw [dif_neg (by omega)]
  have h1 : (k - 1) + 1 = k := by omega
  rwa [h1] at hstep

lemma sigmaIter_beta0_ge_k (k : ℕ) (hk : 1 ≤ k) {t : ℕ} (ht : k ≤ t) :
    sigmaIter k hk t [.beta ⟨0, hk⟩] = sigmaIter k hk (t - k) [.B] := by
  have h1 : t = (t - k) + k := by omega
  conv_lhs => rw [h1]
  rw [sigmaIter_add, sigmaIter_beta0_eq_k]

lemma sigmaIter_A_succ (k : ℕ) (hk : 1 ≤ k) (t : ℕ) :
    sigmaIter k hk (t + 1) [.A] =
      sigmaIter k hk t [.A] ++ sigmaIter k hk t [.beta ⟨0, hk⟩] ++ sigmaIter k hk t [.A] := by
  have h1 : t + 1 = t + 1 := rfl
  rw [sigmaIter_add k hk t 1 [.A]]
  have hbase : sigmaIter k hk 1 [.A] = [.A] ++ [.beta ⟨0, hk⟩] ++ [.A] := rfl
  rw [hbase, sigmaIter_append, sigmaIter_append]

/-- **Exact Morphism Identity:** For every `r ≥ 2` and `t : ℕ`,
    `π_d(σ_k^t(A)) = [0, 0] ++ M r (k + t)` and
    `π_d(σ_k^t(β_0)) = [0, 0] ++ (M r t).map (tau r)`. -/
theorem piWord_sigmaIter_A_and_beta0 (r : ℕ) :
    ∀ t, piWord r (sigmaIter (2 * r + 1) (by omega) t [.A]) = [0, 0] ++ M r (2 * r + 1 + t) ∧
         piWord r (sigmaIter (2 * r + 1) (by omega) t [.beta ⟨0, by omega⟩]) =
           [0, 0] ++ (M r t).map (tau r) := by
  set k := 2 * r + 1
  have hk : 1 ≤ k := by omega
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    have hbeta : piWord r (sigmaIter k hk t [.beta ⟨0, hk⟩]) = [0, 0] ++ (M r t).map (tau r) := by
      by_cases ht : t < k
      · rw [sigmaIter_beta0_lt k hk ht, M_lt_k ht]
        simp [piWord, piBlock]
      · rw [sigmaIter_beta0_ge_k k hk (by omega)]
        have hB : sigmaIter k hk (t - k) [.B] = (sigmaIter k hk (t - k) [.A]).map flipSym := by
          rw [← sigmaIter_map_flip]; rfl
        rw [hB, piWord_map_flip, (ih (t - k) (by omega)).1]
        have hadd : k + (t - k) = t := by omega
        rw [hadd]
        simp [tau_zero]
    refine ⟨?_, hbeta⟩
    cases t with
    | zero =>
      simp only [sigmaIter, Nat.add_zero, M_eq_k, piWord, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, piBlock]
    | succ m =>
      rw [sigmaIter_A_succ, piWord_append, piWord_append]
      rw [(ih m (by omega)).1, (ih m (by omega)).2]
      have hsucc := M_succ_ge_k (r := r) (n := k + m) (by omega)
      have hsub : k + m - (2 * r + 1) = m := by omega
      rw [show k + (m + 1) = (k + m) + 1 by omega, hsucc, hsub]
      simp [k, List.append_assoc]

lemma piWord_sigmaIter_A_F (r t : ℕ) :
    piWord r (sigmaIter (2 * r + 1) (by omega) t [.A]) ++ [0, 0] = F r (2 * r + 1 + t) := by
  rw [(piWord_sigmaIter_A_and_beta0 r t).1]; rfl

/-- The explicit infinite `(2r + 1)`-ary rich word `w_odd r = π_d(σ_k^ω(A))`. -/
def w_odd (r i : ℕ) : ℕ :=
  ([0, 0] ++ M r (2 * r + 1 + i)).getD i 0

lemma w_odd_eq_getElem {r : ℕ} (hr : 2 ≤ r) {i n : ℕ} (hi : i < ([0, 0] ++ M r n).length) :
    w_odd r i = ([0, 0] ++ M r n)[i]'hi := by
  unfold w_odd
  have hi2 : i < ([0, 0] ++ M r (2 * r + 1 + i)).length := by
    have := M_length_ge_id hr i; simp; omega
  have hgetD : ([0, 0] ++ M r (2 * r + 1 + i)).getD i 0 = ([0, 0] ++ M r (2 * r + 1 + i))[i]'hi2 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2]
    rfl
  rw [hgetD]
  symm
  apply getElem_of_getElem?_eq_some hi
  rw [← List.getElem?_eq_getElem hi2]
  by_cases hle : n ≤ 2 * r + 1 + i
  · rcases M_prefix_le hr hle with ⟨t, ht⟩
    have hpre : ([0, 0] ++ M r n) ++ t = [0, 0] ++ M r (2 * r + 1 + i) := by
      rw [List.append_assoc, ht]
    rw [← hpre, List.getElem?_append_left hi]
  · rcases M_prefix_le hr (show 2 * r + 1 + i ≤ n by omega) with ⟨t, ht⟩
    have hpre : ([0, 0] ++ M r (2 * r + 1 + i)) ++ t = [0, 0] ++ M r n := by
      rw [List.append_assoc, ht]
    rw [← hpre, List.getElem?_append_left hi2]

lemma w_odd_lt {r : ℕ} (hr : 2 ≤ r) (i : ℕ) : w_odd r i < 2 * r + 1 := by
  have hi : i < ([0, 0] ++ M r (2 * r + 1 + i)).length := by
    have := M_length_ge_id hr i; simp; omega
  rw [w_odd_eq_getElem hr hi]
  have hmem := List.getElem_mem hi
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with (h | h) | h
  · rw [h]; omega
  · rw [h]; omega
  · exact M_mem_lt hr _ h

lemma factor_w_odd_eq_slice {r : ℕ} (hr : 2 ≤ r) {i m n : ℕ}
    (hlen : i + m ≤ ([0, 0] ++ M r n).length) :
    factor (w_odd r) i m = (([0, 0] ++ M r n).drop i).take m := by
  have hlen' : i + m ≤ 2 + (M r n).length := by
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen; omega
  apply List.ext_getElem
  · simp only [factor_length, List.length_take, List.length_drop, List.length_append,
      List.length_cons, List.length_nil]
    omega
  · intro j h1 h2
    simp only [factor_length] at h1
    simp only [factor, List.getElem_ofFn, List.getElem_take, List.getElem_drop]
    exact w_odd_eq_getElem hr (by omega)

lemma factor_w_odd_infix_F {r : ℕ} (hr : 2 ≤ r) (i m : ℕ) :
    factor (w_odd r) i m <:+: F r (2 * r + 1 + (i + m)) := by
  have hlen : i + m ≤ ([0, 0] ++ M r (2 * r + 1 + (i + m))).length := by
    have := M_length_ge_id hr (i + m); simp; omega
  rw [factor_w_odd_eq_slice hr hlen]
  have h1 : (([0, 0] ++ M r (2 * r + 1 + (i + m))).drop i).take m <:+:
      [0, 0] ++ M r (2 * r + 1 + (i + m)) :=
    (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix
  exact h1.trans ⟨[], [0, 0], by simp [F]⟩

lemma factor_w_odd_prefix_pi {r : ℕ} (hr : 2 ≤ r) (t : ℕ) :
    factor (w_odd r) 0 (piWord r (sigmaIter (2 * r + 1) (by omega) t [.A])).length =
      piWord r (sigmaIter (2 * r + 1) (by omega) t [.A]) := by
  rw [(piWord_sigmaIter_A_and_beta0 r t).1]
  rw [factor_w_odd_eq_slice hr (n := 2 * r + 1 + t) (by simp)]
  simp

end RichWordsOddDisproof
