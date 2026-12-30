module

public import MathProof.RichWords.BlockInvariants
import Mathlib.Tactic

@[expose] public section

/-!
# Lemma 3: Infinite Richness of `w_odd r`

Proves `IsRich (F r n)` for every `n : ℕ` via palindromic closure (`F_isRich`)
and deduces `IsInfRich (w_odd r)` (`w_odd_isInfRich`) for all `r ≥ 2`.
-/

namespace RichWordsOddDisproof

/-!
## Section 6: Lemma 3 — Infinite Richness of `w_odd r`

We prove `IsRich (F r n)` for every `n : ℕ` using Droubay–Justin–Pirillo's
palindromic closure theorem (`IsRich.palClosure`), avoiding any fragile return-word
casework, and deduce `IsInfRich (w_odd r)` for all `r ≥ 2`.
-/

/-- Structural decomposition of `sigmaIter k hk t [.A]` for `t ≤ k` and `t = k + 1`. -/
lemma singleton_infix_iff {α : Type*} {a : α} {l : List α} : [a] <:+: l ↔ a ∈ l :=
  ⟨fun h => h.subset (by simp),
   fun h => by rcases List.append_of_mem h with ⟨s, t, rfl⟩; exact ⟨s, t, by simp⟩⟩

lemma P_prefix_le {r i j : ℕ} (hr : 2 ≤ r) (hij : i ≤ j) (hj : j < 2 * r) :
    P r i <+: P r j := by
  have h := M_prefix_le hr hij
  rwa [M_lt_k (by omega), Pext_lt (by omega), M_lt_k (by omega), Pext_lt hj] at h

lemma sigmaIter_A_decomp_le_k (k : ℕ) (hk : 1 ≤ k) :
    ∀ t (ht : t < k),
      sigmaIter k hk (t + 1) [.A] =
        sigmaIter k hk t [.A] ++ [.beta ⟨t, ht⟩] ++ sigmaIter k hk t [.A] := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ m ih =>
    intro hm
    have hmk : m < k := by omega
    have h1 := ih hmk
    calc sigmaIter k hk (m + 2) [.A]
        = sigmaList k hk (sigmaIter k hk (m + 1) [.A]) := rfl
      _ = sigmaList k hk (sigmaIter k hk m [.A] ++ [.beta ⟨m, hmk⟩] ++ sigmaIter k hk m [.A]) := by rw [h1]
      _ = sigmaIter k hk (m + 1) [.A] ++ sigma k hk (.beta ⟨m, hmk⟩) ++ sigmaIter k hk (m + 1) [.A] := by
          simp only [sigmaList_append]; simp [sigmaIter, sigmaList]
      _ = sigmaIter k hk (m + 1) [.A] ++ [.beta ⟨m + 1, hm⟩] ++ sigmaIter k hk (m + 1) [.A] := by
          simp [sigma, hm]

lemma sigmaIter_A_decomp_k_succ (k : ℕ) (hk : 1 ≤ k) :
    sigmaIter k hk (k + 1) [.A] =
      sigmaIter k hk k [.A] ++ [.B] ++ sigmaIter k hk k [.A] := by
  have hk1 : k - 1 < k := by omega
  have h1 := sigmaIter_A_decomp_le_k k hk (k - 1) hk1
  rw [show k - 1 + 1 = k by omega] at h1
  have hstep : sigmaList k hk (sigmaIter k hk (k - 1) [.A]) = sigmaIter k hk k [.A] := by
    change sigmaIter k hk (k - 1 + 1) [.A] = sigmaIter k hk k [.A]
    rw [show k - 1 + 1 = k by omega]
  calc sigmaIter k hk (k + 1) [.A]
      = sigmaList k hk (sigmaIter k hk k [.A]) := rfl
    _ = sigmaList k hk (sigmaIter k hk (k - 1) [.A] ++ [.beta ⟨k - 1, hk1⟩] ++ sigmaIter k hk (k - 1) [.A]) := by
        rw [h1]
    _ = sigmaIter k hk k [.A] ++ sigma k hk (.beta ⟨k - 1, hk1⟩) ++ sigmaIter k hk k [.A] := by
        simp only [sigmaList_append, hstep]; simp [sigmaList]
    _ = sigmaIter k hk k [.A] ++ [.B] ++ sigmaIter k hk k [.A] := by
        have hnot : ¬ (k - 1 + 1 < k) := by omega
        simp [sigma, hnot]

lemma sigmaIter_B_eq_map_flip (k : ℕ) (hk : 1 ≤ k) (t : ℕ) :
    sigmaIter k hk t [.B] = (sigmaIter k hk t [.A]).map flipSym := by
  have hB : ([.B] : List (Sym k)) = ([.A] : List (Sym k)).map flipSym := rfl
  rw [hB, sigmaIter_map_flip]

lemma sigmaIter_A_decomp_2k1 (k : ℕ) (hk : 1 ≤ k) :
    sigmaIter k hk (2 * k + 1) [.A] =
      sigmaIter k hk (2 * k) [.A] ++ (sigmaIter k hk k [.A]).map flipSym ++ sigmaIter k hk (2 * k) [.A] := by
  calc sigmaIter k hk (2 * k + 1) [.A]
      = sigmaIter k hk k (sigmaIter k hk (k + 1) [.A]) := by
        rw [← sigmaIter_add]; congr 1; omega
    _ = sigmaIter k hk k (sigmaIter k hk k [.A] ++ [.B] ++ sigmaIter k hk k [.A]) := by
        rw [sigmaIter_A_decomp_k_succ k hk]
    _ = sigmaIter k hk (2 * k) [.A] ++ sigmaIter k hk k [.B] ++ sigmaIter k hk (2 * k) [.A] := by
        simp only [sigmaIter_append, ← sigmaIter_add, show k + k = 2 * k by omega]
    _ = sigmaIter k hk (2 * k) [.A] ++ (sigmaIter k hk k [.A]).map flipSym ++ sigmaIter k hk (2 * k) [.A] := by
        rw [sigmaIter_B_eq_map_flip]

/-- In `sigmaIter k hk (2*k + 2) [.A]`, every `.A` EXCEPT the unique center index
    `idx_mid = (sigmaIter k hk (2*k + 1) [.A]).length + (sigmaIter k hk k [.A]).length`
    is part of `[.A, .beta 0, .A]`. -/
lemma sigmaIter_A_2k2_every_A_except_mid (k : ℕ) (hk : 1 ≤ k) {i : ℕ}
    (hi : (sigmaIter k hk (2 * k + 2) [.A])[i]? = some .A)
    (hne : i ≠ (sigmaIter k hk (2 * k + 1) [.A]).length + (sigmaIter k hk k [.A]).length) :
    ((sigmaIter k hk (2 * k + 2) [.A])[i + 1]? = some (.beta ⟨0, hk⟩) ∧
     (sigmaIter k hk (2 * k + 2) [.A])[i + 2]? = some .A) ∨
    (2 ≤ i ∧ (sigmaIter k hk (2 * k + 2) [.A])[i - 2]? = some .A ∧
     (sigmaIter k hk (2 * k + 2) [.A])[i - 1]? = some (.beta ⟨0, hk⟩)) := by
  set z := sigmaIter k hk (2 * k + 1) [.A]
  have hz_eq : sigmaIter k hk (2 * k + 2) [.A] = sigmaList k hk z := rfl
  rw [hz_eq] at hi ⊢
  have hi_lt : i < (sigmaList k hk z).length := by
    by_contra hge; rw [List.getElem?_eq_none (by omega)] at hi; simp at hi
  rcases sigmaList_locate k hk z hi_lt with ⟨p, hp, d, hd, rfl, hg⟩
  rw [hg] at hi
  have heq := Option.some.inj hi
  have hget_at : ∀ d' (hd' : d' < (sigma k hk (z[p]'hp)).length),
      (sigmaList k hk z)[symPos k hk z p + d']? = some ((sigma k hk (z[p]'hp))[d']'hd') :=
    fun d' hd' => flatMap_getElem?_at (sigma k hk) z hp hd'
  cases hzp : z[p]'hp with
  | A =>
    simp only [hzp, sigma, List.length_cons, List.length_nil] at hd heq
    rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with rfl | rfl | rfl
    · left
      refine ⟨?_, ?_⟩
      · rw [Nat.add_zero]; simpa [hzp, sigma] using hget_at 1 (by rw [hzp]; simp [sigma])
      · rw [Nat.add_zero]; simpa [hzp, sigma] using hget_at 2 (by rw [hzp]; simp [sigma])
    · simp at heq
    · right
      refine ⟨by omega, ?_, ?_⟩
      · rw [show symPos k hk z p + 2 - 2 = symPos k hk z p + 0 by omega]
        simpa [hzp, sigma] using hget_at 0 (by rw [hzp]; simp [sigma])
      · rw [show symPos k hk z p + 2 - 1 = symPos k hk z p + 1 by omega]
        simpa [hzp, sigma] using hget_at 1 (by rw [hzp]; simp [sigma])
  | B =>
    simp only [hzp, sigma, List.length_cons, List.length_nil] at hd heq
    rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with rfl | rfl | rfl <;> simp at heq
  | beta j =>
    simp only [hzp, sigma] at hd heq
    by_cases hlt : j.val + 1 < k <;> simp [hlt] at hd heq
  | alpha j =>
    exfalso
    simp only [hzp, sigma] at hd heq
    by_cases hlt : j.val + 1 < k
    · simp [hlt] at hd heq
    · simp only [hlt, ↓reduceDIte, List.length_singleton] at hd heq
      have hd0 : d = 0 := by omega
      subst hd0
      have hk1 : k - 1 < k := by omega
      have hj_eq : j = ⟨k - 1, hk1⟩ := Fin.ext (by have := j.isLt; simp; omega)
      subst hj_eq
      -- Show p MUST be (Z (2k)).length + (Z (k - 1)).length!
      have hdecomp : z = sigmaIter k hk (2 * k) [.A] ++
          (sigmaIter k hk (k - 1) [.A]).map flipSym ++
          [.alpha ⟨k - 1, by omega⟩] ++
          (sigmaIter k hk (k - 1) [.A]).map flipSym ++
          sigmaIter k hk (2 * k) [.A] := by
        have h1 := sigmaIter_A_decomp_2k1 k hk
        have h2 := sigmaIter_A_decomp_le_k k hk (k - 1) (by omega)
        rw [show k - 1 + 1 = k by omega] at h2
        calc z = sigmaIter k hk (2 * k) [.A] ++ (sigmaIter k hk k [.A]).map flipSym ++
                  sigmaIter k hk (2 * k) [.A] := h1
          _ = sigmaIter k hk (2 * k) [.A] ++
                (sigmaIter k hk (k - 1) [.A] ++ [Sym.beta ⟨k - 1, hk1⟩] ++ sigmaIter k hk (k - 1) [.A]).map flipSym ++
                sigmaIter k hk (2 * k) [.A] := by rw [h2]
          _ = _ := by simp [flipSym, List.append_assoc]
      have hno1 : Sym.alpha ⟨k - 1, hk1⟩ ∉ sigmaIter k hk (2 * k) [.A] := by
        intro hmem; have := (sigmaIter_A_mem_bounds k hk (2 * k)).2.2 ⟨k - 1, hk1⟩ hmem; omega
      have hno2 : Sym.alpha ⟨k - 1, hk1⟩ ∉ (sigmaIter k hk (k - 1) [.A]).map flipSym := by
        intro hmem
        rw [List.mem_map] at hmem
        rcases hmem with ⟨x, hx, hxf⟩
        have hxb : x = Sym.beta ⟨k - 1, hk1⟩ := by
          have := congrArg flipSym hxf
          rw [flipSym_invol] at this; exact this
        subst hxb
        have := (sigmaIter_A_mem_bounds k hk (k - 1)).1 ⟨k - 1, hk1⟩ hx; omega
      set L1 := (sigmaIter k hk (2 * k) [.A]).length
      set L2 := (sigmaIter k hk (k - 1) [.A]).length
      have hp_eq : p = L1 + L2 := by
        have hget : z[p]? = some (.alpha ⟨k - 1, hk1⟩) := by
          rw [List.getElem?_eq_getElem hp, hzp]
        by_contra hp_ne
        rcases lt_or_gt_of_ne hp_ne with hltp | hgtp
        · have hmem : Sym.alpha ⟨k - 1, hk1⟩ ∈
              sigmaIter k hk (2 * k) [.A] ++ (sigmaIter k hk (k - 1) [.A]).map flipSym := by
            have h1 : (sigmaIter k hk (2 * k) [.A] ++ (sigmaIter k hk (k - 1) [.A]).map flipSym)[p]? =
                some (.alpha ⟨k - 1, hk1⟩) := by
              rw [hdecomp] at hget
              have hrew : sigmaIter k hk (2 * k) [.A] ++ (sigmaIter k hk (k - 1) [.A]).map flipSym ++
                  [.alpha ⟨k - 1, hk1⟩] ++ (sigmaIter k hk (k - 1) [.A]).map flipSym ++
                  sigmaIter k hk (2 * k) [.A] =
                  (sigmaIter k hk (2 * k) [.A] ++ (sigmaIter k hk (k - 1) [.A]).map flipSym) ++
                  ([.alpha ⟨k - 1, hk1⟩] ++ (sigmaIter k hk (k - 1) [.A]).map flipSym ++
                  sigmaIter k hk (2 * k) [.A]) := by simp [List.append_assoc]
              rw [hrew, List.getElem?_append_left (by simp [L1, L2]; omega)] at hget
              exact hget
            exact List.mem_of_getElem? h1
          rw [List.mem_append] at hmem
          rcases hmem with hm | hm
          · exact hno1 hm
          · exact hno2 hm
        · have hmem : Sym.alpha ⟨k - 1, hk1⟩ ∈
              (sigmaIter k hk (k - 1) [.A]).map flipSym ++ sigmaIter k hk (2 * k) [.A] := by
            have h1 : ((sigmaIter k hk (k - 1) [.A]).map flipSym ++ sigmaIter k hk (2 * k) [.A])[p - (L1 + L2 + 1)]? =
                some (.alpha ⟨k - 1, hk1⟩) := by
              rw [hdecomp] at hget
              have hrew : sigmaIter k hk (2 * k) [.A] ++ (sigmaIter k hk (k - 1) [.A]).map flipSym ++
                  [.alpha ⟨k - 1, hk1⟩] ++ (sigmaIter k hk (k - 1) [.A]).map flipSym ++
                  sigmaIter k hk (2 * k) [.A] =
                  (sigmaIter k hk (2 * k) [.A] ++ (sigmaIter k hk (k - 1) [.A]).map flipSym ++
                  [.alpha ⟨k - 1, hk1⟩]) ++
                  ((sigmaIter k hk (k - 1) [.A]).map flipSym ++ sigmaIter k hk (2 * k) [.A]) := by
                simp [List.append_assoc]
              rw [hrew, List.getElem?_append_right (by simp [L1, L2]; omega)] at hget
              have hlen_pre : (sigmaIter k hk (2 * k) [.A] ++ (sigmaIter k hk (k - 1) [.A]).map flipSym ++
                  [Sym.alpha ⟨k - 1, hk1⟩]).length = L1 + L2 + 1 := by simp [L1, L2]; omega
              rwa [hlen_pre] at hget
            exact List.mem_of_getElem? h1
          rw [List.mem_append] at hmem
          rcases hmem with hm | hm
          · exact hno2 hm
          · exact hno1 hm
      apply hne
      rw [Nat.add_zero, hp_eq]
      unfold symPos
      have htake_eq : z.take (L1 + L2) =
          sigmaIter k hk (2 * k) [.A] ++ (sigmaIter k hk (k - 1) [.A]).map flipSym := by
        rw [hdecomp]
        have hrew : sigmaIter k hk (2 * k) [.A] ++ (sigmaIter k hk (k - 1) [.A]).map flipSym ++
            [.alpha ⟨k - 1, hk1⟩] ++ (sigmaIter k hk (k - 1) [.A]).map flipSym ++
            sigmaIter k hk (2 * k) [.A] =
            (sigmaIter k hk (2 * k) [.A] ++ (sigmaIter k hk (k - 1) [.A]).map flipSym) ++
            ([.alpha ⟨k - 1, hk1⟩] ++ (sigmaIter k hk (k - 1) [.A]).map flipSym ++
            sigmaIter k hk (2 * k) [.A]) := by simp [List.append_assoc]
        rw [hrew, show L1 + L2 = (sigmaIter k hk (2 * k) [.A] ++ (sigmaIter k hk (k - 1) [.A]).map flipSym).length by
            simp [L1, L2], List.take_left]
      rw [htake_eq, sigmaList_append, List.length_append, sigmaList_map_flip, List.length_map]
      have hlen1 : (sigmaList k hk (sigmaIter k hk (2 * k) [.A])).length =
          (sigmaIter k hk (2 * k + 1) [.A]).length := rfl
      have hlen2 : (sigmaList k hk (sigmaIter k hk (k - 1) [.A])).length =
          (sigmaIter k hk k [.A]).length := by
        show (sigmaIter k hk (k - 1 + 1) [.A]).length = (sigmaIter k hk k [.A]).length
        rw [show k - 1 + 1 = k by omega]
      rw [hlen1, hlen2]

/-- Helper: `ValidZ` is preserved under `sigmaIter`. -/
lemma validZ_sigmaIter {k : ℕ} {hk : 1 ≤ k} (t : ℕ) {z : List (Sym k)} (hz : ValidZ k hk z) :
    ValidZ k hk (sigmaIter k hk t z) := by
  induction t with
  | zero => exact hz
  | succ m ih => exact validZ_sigmaList ih

lemma validZ_A (k : ℕ) (hk : 1 ≤ k) : ValidZ k hk [.A] :=
  { nonempty := by simp
    first_AB := Or.inl rfl
    last_AB := Or.inl rfl
    no_AA := fun i ⟨h1, h2⟩ => by cases i <;> simp at h1 h2
    no_BB := fun i ⟨h1, h2⟩ => by cases i <;> simp at h1 h2
    beta_flank := fun i j h => by cases i <;> simp at h
    alpha_flank := fun i j h => by cases i <;> simp at h }

lemma validZ_A_beta0_A (k : ℕ) (hk : 1 ≤ k) : ValidZ k hk [.A, .beta ⟨0, hk⟩, .A] := by
  have : ([.A, .beta ⟨0, hk⟩, .A] : List (Sym k)) = sigmaList k hk [.A] := by simp [sigmaList, sigma]
  rw [this]; exact validZ_sigmaList (validZ_A k hk)

/-- For every `n ≥ 2 * r + 2`, `F r (n - 1)` occurs in `F r n` ONLY at index `0` or at the end
    (never strictly in the interior of `F r n`). -/
lemma F_pred_no_interior_occ {r n : ℕ} (hr : 2 ≤ r) (hn : 2 * r + 2 ≤ n)
    {pre suf : List ℕ} (h : pre ++ F r (n - 1) ++ suf = F r n) :
    pre = [] ∨ suf = [] := by
  set k := 2 * r + 1
  have hk : 1 ≤ k := by omega
  set d := n - 1 - k
  have hFn1 : F r (n - 1) = renderBlocks r (expandWord k hk (sigmaIter k hk d [.A])) ++ [0, 0] := by
    rw [← piWord_eq_renderBlocks, piWord_sigmaIter_A_F r d, show k + d = n - 1 by omega]
  have hFn : F r n = renderBlocks r (expandWord k hk (sigmaIter k hk d [.A, .beta ⟨0, hk⟩, .A])) ++ [0, 0] := by
    have h1 : sigmaIter k hk d [.A, .beta ⟨0, hk⟩, .A] = sigmaIter k hk (d + 1) [.A] := by
      have : ([.A, .beta ⟨0, hk⟩, .A] : List (Sym k)) = sigmaIter k hk 1 [.A] := by
        simp [sigmaIter, sigmaList, sigma]
      rw [this, ← sigmaIter_add]
    rw [h1, ← piWord_eq_renderBlocks, piWord_sigmaIter_A_F r (d + 1), show k + (d + 1) = n by omega]
  rw [hFn1, hFn] at h
  rcases infix_renderBlocks_parse hr h with ⟨t_b, _, hpos_b, htake_b⟩
  have hsp_b : (expandWord k hk (sigmaIter k hk d [.A, .beta ⟨0, hk⟩, .A])).take t_b ++
      expandWord k hk (sigmaIter k hk d [.A]) ++
      (expandWord k hk (sigmaIter k hk d [.A, .beta ⟨0, hk⟩, .A])).drop
        (t_b + (expandWord k hk (sigmaIter k hk d [.A])).length) =
      expandWord k hk (sigmaIter k hk d [.A, .beta ⟨0, hk⟩, .A]) := by
    calc _ = (expandWord k hk _).take t_b ++ ((expandWord k hk _).drop t_b).take _ ++ _ := by rw [htake_b]
      _ = (expandWord k hk _).take (t_b + _) ++ _ := by rw [List.take_add]
      _ = _ := List.take_append_drop _ _
  have hz1 : ValidZ k hk (sigmaIter k hk d [.A, .beta ⟨0, hk⟩, .A]) :=
    validZ_sigmaIter d (validZ_A_beta0_A k hk)
  have hu1 : ValidZ k hk (sigmaIter k hk d [.A]) :=
    validZ_sigmaIter d (validZ_A k hk)
  rcases expandWord_infix_parse hz1 hu1 hsp_b with ⟨t_s, _, hpos_s, htake_s⟩
  have hsp_s : (sigmaIter k hk d [.A, .beta ⟨0, hk⟩, .A]).take t_s ++
      sigmaIter k hk d [.A] ++
      (sigmaIter k hk d [.A, .beta ⟨0, hk⟩, .A]).drop (t_s + (sigmaIter k hk d [.A]).length) =
      sigmaIter k hk d [.A, .beta ⟨0, hk⟩, .A] := by
    calc _ = (sigmaIter k hk d _).take t_s ++ ((sigmaIter k hk d _).drop t_s).take _ ++ _ := by rw [htake_s]
      _ = (sigmaIter k hk d _).take (t_s + _) ++ _ := by rw [List.take_add]
      _ = _ := List.take_append_drop _ _
  rcases sigmaIter_infix_parse d (validZ_A_beta0_A k hk) (validZ_A k hk) hsp_s with
    ⟨idx, hidx_le, hpos_idx, htake_idx⟩
  simp only [List.length_cons, List.length_nil] at hidx_le htake_idx
  rcases (show idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 by omega) with rfl | rfl | rfl | rfl
  · left
    have ht_s0 : t_s = 0 := by
      have hnil : sigmaIter k hk d ([] : List (Sym k)) = [] := by
        induction d with | zero => rfl | succ m ihm => simp [sigmaIter, sigmaList, ihm]
      have hlen_take : ((sigmaIter k hk d [.A, .beta ⟨0, hk⟩, .A]).take t_s).length = 0 := by
        simpa [hnil] using hpos_idx
      have hts_le : t_s ≤ (sigmaIter k hk d [.A, .beta ⟨0, hk⟩, .A]).length := by
        by_contra hgt; rw [List.take_of_length_le (by omega)] at hlen_take
        exact hz1.nonempty (List.eq_nil_of_length_eq_zero hlen_take)
      rw [List.length_take_of_le hts_le] at hlen_take; exact hlen_take
    have ht_b0 : t_b = 0 := by
      have hlen_take : ((expandWord k hk (sigmaIter k hk d [.A, .beta ⟨0, hk⟩, .A])).take t_b).length = 0 := by
        simpa [ht_s0, expandWord] using hpos_s
      rw [List.length_take_of_le (by omega)] at hlen_take; exact hlen_take
    rw [ht_b0, blockPos_zero] at hpos_b
    exact List.eq_nil_of_length_eq_zero hpos_b
  · simp at htake_idx
  · right
    have htake2 : ([.A, .beta ⟨0, hk⟩, .A] : List (Sym k)).take 2 = [.A, .beta ⟨0, hk⟩] := rfl
    rw [htake2] at hpos_idx
    have ht_s_eq : t_s = (sigmaIter k hk d [.A, .beta ⟨0, hk⟩]).length := by
      have hts_le : t_s ≤ (sigmaIter k hk d [.A, .beta ⟨0, hk⟩, .A]).length := by
        have hlen := congrArg List.length hsp_s
        simp only [List.length_append] at hlen
        by_contra hgt
        rw [List.take_of_length_le (by omega)] at hsp_s
        have hlen2 := congrArg List.length hsp_s
        simp only [List.length_append] at hlen2
        have hpos_u : 0 < (sigmaIter k hk d [.A]).length := List.length_pos_iff_ne_nil.mpr hu1.nonempty
        omega
      rw [List.length_take_of_le hts_le] at hpos_idx; exact hpos_idx
    have htake_s_eq : (sigmaIter k hk d [.A, .beta ⟨0, hk⟩, .A]).take t_s =
        sigmaIter k hk d [.A, .beta ⟨0, hk⟩] := by
      have hsp3 : sigmaIter k hk d [.A, .beta ⟨0, hk⟩, .A] =
          sigmaIter k hk d [.A, .beta ⟨0, hk⟩] ++ sigmaIter k hk d [.A] := by
        rw [← sigmaIter_append]; rfl
      rw [hsp3, ht_s_eq, List.take_left]
    rw [htake_s_eq] at hpos_s
    have ht_b_eq : t_b = (expandWord k hk (sigmaIter k hk d [.A, .beta ⟨0, hk⟩])).length := by
      rw [List.length_take_of_le (by omega)] at hpos_s; exact hpos_s
    have htake_b_eq : (expandWord k hk (sigmaIter k hk d [.A, .beta ⟨0, hk⟩, .A])).take t_b =
        expandWord k hk (sigmaIter k hk d [.A, .beta ⟨0, hk⟩]) := by
      have hsp3 : expandWord k hk (sigmaIter k hk d [.A, .beta ⟨0, hk⟩, .A]) =
          expandWord k hk (sigmaIter k hk d [.A, .beta ⟨0, hk⟩]) ++
          expandWord k hk (sigmaIter k hk d [.A]) := by
        rw [← expandWord_append, ← sigmaIter_append]; rfl
      rw [hsp3, ht_b_eq, List.take_left]
    have hpre_len : pre.length = (renderBlocks r (expandWord k hk (sigmaIter k hk d [.A, .beta ⟨0, hk⟩]))).length := by
      rw [hpos_b]; unfold blockPos; rw [htake_b_eq]
    have htot := congrArg List.length h
    have hsp3 : renderBlocks r (expandWord k hk (sigmaIter k hk d [.A, .beta ⟨0, hk⟩, .A])) =
        renderBlocks r (expandWord k hk (sigmaIter k hk d [.A, .beta ⟨0, hk⟩])) ++
        renderBlocks r (expandWord k hk (sigmaIter k hk d [.A])) := by
      rw [← renderBlocks_append, ← expandWord_append, ← sigmaIter_append]; rfl
    rw [hsp3] at htot
    simp only [List.length_append] at htot
    exact List.eq_nil_of_length_eq_zero (by omega)
  · simp at htake_idx

/-- Any nonempty `0`-free factor of `renderBlocks r bs ++ [0, 0]` lies inside `blockWord r b`
    for some `b ∈ bs`. -/
lemma zero_free_infix_renderBlocks {r : ℕ} (hr : 2 ≤ r) {bs : List (ElemBlock (2 * r + 1))}
    {u : List ℕ} (hu_ne : u ≠ []) (hno0 : 0 ∉ u) (hinf : u <:+: renderBlocks r bs ++ [0, 0]) :
    ∃ b ∈ bs, u <:+: blockWord r b := by
  have hno00 : ¬ ([0, 0] <:+: u) := by
    intro h00; exact hno0 (h00.subset (by simp))
  rcases factor_no_zero_zero_in_block hr hinf hno00 with hle1 | ⟨b, hb, hsub⟩
  · -- u = [c] with c ≠ 0: check membership in renderBlocks r bs ++ [0, 0]
    have hu_len : u.length = 1 := by
      have : 0 < u.length := List.length_pos_iff_ne_nil.mpr hu_ne; omega
    obtain ⟨c, rfl⟩ : ∃ c, u = [c] := by
      cases u with
      | nil => exact absurd rfl hu_ne
      | cons a l =>
        simp at hu_len; subst hu_len; exact ⟨a, rfl⟩
    have hc_ne0 : c ≠ 0 := fun h => hno0 (by simp [h])
    have hc_mem : c ∈ renderBlocks r bs ++ [0, 0] := hinf.subset (by simp)
    rw [List.mem_append] at hc_mem
    rcases hc_mem with hm | hm
    · have hmem_bs : ∀ l : List (ElemBlock (2 * r + 1)), c ∈ renderBlocks r l → ∃ b ∈ l, [c] <:+: blockWord r b := by
        intro l
        induction l with
        | nil => intro hm'; simp [renderBlocks] at hm'
        | cons b bs ih =>
          intro hm'
          rw [renderBlocks_cons] at hm'
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm'
          rcases hm' with ((rfl | rfl) | hmb) | hmbs
          · exact absurd rfl hc_ne0
          · exact absurd rfl hc_ne0
          · exact ⟨b, List.mem_cons_self, singleton_infix_iff.mpr hmb⟩
          · rcases ih hmbs with ⟨b', hb', hsub'⟩
            exact ⟨b', List.mem_cons_of_mem b hb', hsub'⟩
      exact hmem_bs bs hm
    · simp at hm; exact absurd hm hc_ne0
  · refine ⟨b, hb, ?_⟩
    rcases hsub with ⟨s, t, hst⟩
    have hs_pos : 1 ≤ s.length := by
      by_contra h0
      have hs_nil : s = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hs_nil
      have h0_mem : 0 ∈ u := by
        have hget := congrArg (fun l => l[0]?) hst
        have hu_pos : 0 < u.length := List.length_pos_iff_ne_nil.mpr hu_ne
        simp only [List.nil_append, List.append_assoc, List.getElem?_append_left hu_pos,
            List.cons_append, List.getElem?_cons_zero] at hget
        exact List.mem_of_getElem? hget
      exact hno0 h0_mem
    have ht_pos : 1 ≤ t.length := by
      by_contra h0
      have ht_nil : t = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst ht_nil
      have h0_mem : 0 ∈ u := by
        have hget := congrArg (fun l => l[l.length - 1]?) hst
        have hu_pos : 0 < u.length := List.length_pos_iff_ne_nil.mpr hu_ne
        simp only [List.append_nil] at hget
        have hlast_r : ([0] ++ blockWord r b ++ [0])[([0] ++ blockWord r b ++ [0]).length - 1]? = some 0 := by
          rw [List.getElem?_append_right (by simp)]
          have : ([0] ++ blockWord r b ++ [0]).length - 1 - ([0] ++ blockWord r b).length = 0 := by simp
          rw [this]; rfl
        have hlast_l : (s ++ u)[(s ++ u).length - 1]? = u[u.length - 1]? := by
          rw [List.getElem?_append_right (by simp; omega)]
          congr 1; simp; omega
        rw [hlast_l, hlast_r] at hget
        exact List.mem_of_getElem? hget
      exact hno0 h0_mem
    refine ⟨s.drop 1, t.dropLast, ?_⟩
    have h1 := congrArg (fun l => (l.drop 1).dropLast) hst
    have hdrop1 : (s ++ u ++ t).drop 1 = s.drop 1 ++ u ++ t := by
      rw [List.append_assoc, List.drop_append_of_le_length hs_pos, List.append_assoc]
    have ht_ne : t ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hdl : (s.drop 1 ++ u ++ t).dropLast = s.drop 1 ++ u ++ t.dropLast :=
      List.dropLast_append_of_ne_nil ht_ne
    have hrhs : (([0] ++ blockWord r b ++ [0]).drop 1).dropLast = blockWord r b := by
      simp [List.dropLast_concat]
    rw [hdrop1, hdl, hrhs] at h1
    exact h1

/-- Base richness: `IsRich (F r n)` for all `n ≤ 2 * r + 1`. -/
lemma F_isRich_base {r n : ℕ} (hr : 2 ≤ r) (hn : n ≤ 2 * r + 1) : IsRich (F r n) := by
  have hP_rich : ∀ j (hj : j < 2 * r), IsRich (P r j) := by
    intro j hj
    exact (B_R_isRich hr).2.of_infix (P_prefix_R hr hj).isInfix
  have h00_P_rich : ∀ j (hj : j < 2 * r), IsRich ([0, 0] ++ P r j ++ [0, 0]) := by
    intro j hj
    have hno0 : 0 ∉ P r j := fun h => by have := P_mem_bounds hr hj h; omega
    have hP_ne : P r j ≠ [] := List.ne_nil_of_length_pos (P_length_pos hr hj)
    have h1 : IsRich ([0] ++ P r j) := by
      rw [show [0] ++ P r j = (P r j ++ [0]).reverse by
        rw [List.reverse_append, P_isPal hr hj]; rfl]
      apply IsRich.reverse
      exact (hP_rich j hj).append_singleton [0] (by simp) rfl ⟨P r j, by simp⟩
        (fun hinf => hno0 (singleton_infix_iff.mp hinf))
    have h2 : IsRich ([0, 0] ++ P r j) := by
      rw [show [0, 0] ++ P r j = ((P r j ++ [0]) ++ [0]).reverse by
        rw [List.reverse_append, List.reverse_append, P_isPal hr hj]; rfl]
      apply IsRich.reverse
      have h1' : IsRich (P r j ++ [0]) := by
        have h := h1.reverse
        rw [List.reverse_append, P_isPal hr hj] at h
        exact h
      exact h1'.append_singleton [0, 0] (by simp) rfl ⟨P r j, by simp⟩ (by
        rintro ⟨s, t, hst⟩
        have hlen := congrArg List.length hst
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen
        have h0in : 0 ∈ P r j := by
          have hs_lt : s.length < (P r j).length := by omega
          have hget := congrArg (fun l => l[s.length]?) hst
          rw [List.append_assoc, List.getElem?_append_right (le_refl _), Nat.sub_self] at hget
          simp only [List.cons_append, List.getElem?_cons_zero] at hget
          rw [List.getElem?_append_left hs_lt] at hget
          exact List.mem_of_getElem? hget.symm
        exact hno0 h0in)
    -- Now append [0] (pal suffix [0] ++ P r j ++ [0]) and [0] (pal suffix [0, 0] ++ P r j ++ [0, 0])!
    have h3 : IsRich ([0, 0] ++ P r j ++ [0]) := by
      refine h2.append_singleton ([0] ++ P r j ++ [0]) (by simp)
        (by simpa [List.append_assoc] using isPal_append_reverse [0] (P r j) (P_isPal hr hj))
        ⟨[0], by simp [List.append_assoc]⟩ ?_
      rintro ⟨s, t, hst⟩
      have hlen := congrArg List.length hst
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen
      have h0in : 0 ∈ P r j := by
        have hP_pos := P_length_pos hr hj
        have hidx : s.length + 1 + (P r j).length ≥ 2 := by omega
        have hidx_lt : s.length + 1 + (P r j).length < ([0, 0] ++ P r j).length := by
          simp only [List.length_append, List.length_cons, List.length_nil]; omega
        have hget := congrArg (fun l => l[s.length + 1 + (P r j).length]?) hst
        have hl : (s ++ ([0] ++ P r j ++ [0]) ++ t)[s.length + 1 + (P r j).length]? = some 0 := by
          rw [List.append_assoc, List.getElem?_append_right (by omega),
              show s.length + 1 + (P r j).length - s.length = 1 + (P r j).length by omega,
              List.getElem?_append_left (by simp; omega),
              List.getElem?_append_right (by simp)]
          have hsub : 1 + (P r j).length - ([0] ++ P r j).length = 0 := by simp; omega
          rw [hsub]; rfl
        rw [hl, List.getElem?_append_right (by simp; omega)] at hget
        exact List.mem_of_getElem? hget.symm
      exact hno0 h0in
    have h4 : IsRich (([0, 0] ++ P r j ++ [0]) ++ [0]) := by
      refine h3.append_singleton ([0, 0] ++ P r j ++ [0, 0]) (by simp)
        (by simpa [List.append_assoc] using isPal_append_reverse [0, 0] (P r j) (P_isPal hr hj))
        ⟨[], by simp [List.append_assoc]⟩ ?_
      rintro ⟨s, t, hst⟩
      have hlen := congrArg List.length hst
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen
      omega
    simpa [List.append_assoc] using h4
  by_cases h1 : n < 2 * r
  · unfold F; rw [M_lt_k (by omega), Pext_lt h1]; exact h00_P_rich n h1
  · have hF_top_rich : IsRich (F r (2 * r)) := by
      -- F r (2r) = [0, 0] ++ R r ++ [0] ++ R r ++ [0, 0] = ([0, 0] ++ R r) ++ [0] ++ ([0, 0] ++ R r).reverse!
      have hno0 : 0 ∉ R r := fun h => by have := R_mem_bounds hr h; omega
      have hR_pal : IsPal (R r) := R_isPal hr
      have h2R : IsRich ([0, 0] ++ R r) := by
        have hfull := h00_P_rich (2 * r - 1) (by omega)
        rw [P_last hr] at hfull
        exact hfull.of_infix ⟨[], [0, 0], by simp⟩
      have h2R0 : IsRich ([0, 0] ++ R r ++ [0]) := by
        have hfull := h00_P_rich (2 * r - 1) (by omega)
        rw [P_last hr] at hfull
        exact hfull.of_infix ⟨[], [0], by simp [List.append_assoc]⟩
      -- Wait: can we apply IsRich.palClosure with p = [0, 0] ++ R r, s = [0]?
      -- NO! [0] occurs in [0, 0] ++ R r! Instead apply IsRich.palClosure to p = [0] ++ R r? Still no.
      -- Direct 1-letter extension from [0, 0] ++ R r ++ [0] across R r, then [0], [0]!
      have hmid : IsRich ([0, 0] ++ R r ++ [0] ++ R r) := by
        rw [isRich_iff_hasUniPalSuffix]
        have hbase := (isRich_iff_hasUniPalSuffix _).mp h2R0
        intro m hm1 hmle
        by_cases hle0 : m ≤ ([0, 0] ++ R r ++ [0]).length
        · rw [List.take_append_of_le_length hle0]
          exact hbase m hm1 hle0
        · set t := m - ([0, 0] ++ R r ++ [0]).length
          have ht1 : 1 ≤ t := by omega
          have htle : t ≤ (R r).length := by
            simp only [List.length_append, List.length_cons, List.length_nil] at hmle ⊢
            change m - ([0, 0] ++ R r ++ [0]).length ≤ (R r).length
            simp only [List.length_append, List.length_cons, List.length_nil]; omega
          have htake : ([0, 0] ++ R r ++ [0] ++ R r).take m = [0, 0] ++ R r ++ [0] ++ (R r).take t := by
            rw [List.take_append, List.take_of_length_le (by omega)]
          rw [htake]
          let u := ((R r).take t).reverse ++ [0] ++ (R r).take t
          refine ⟨u, by simp [u], ?_, ?_, ?_⟩
          · simpa [u, List.append_assoc] using isPal_append_reverse ((R r).take t).reverse [0] rfl |> fun h => by
              simpa [List.reverse_reverse] using h
          · refine ⟨[0, 0] ++ (R r).take ((R r).length - t), ?_⟩
            have hrev : ((R r).take t).reverse = (R r).drop ((R r).length - t) := by
              have h1 : ((R r).take t).reverse = ((R r).reverse.take t).reverse := by rw [hR_pal]
              rw [h1, List.reverse_take, List.reverse_reverse, List.length_reverse]
            simp only [u, hrev, ← List.append_assoc]
            rw [List.append_assoc [0, 0], List.take_append_drop]
          · rintro ⟨a, b, hab⟩
            have hne_t : (R r).take t ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
            rw [List.dropLast_append_of_ne_nil hne_t] at hab
            have hlen_t : ((R r).take t).length = t := List.length_take_of_le htle
            have h0_at : ([0, 0] ++ R r ++ [0] ++ ((R r).take t).dropLast)[a.length + t]? = some 0 := by
              rw [← hab, List.append_assoc, List.getElem?_append_right (by omega),
                  show a.length + t - a.length = t by omega,
                  List.getElem?_append_left (by simp [u, hlen_t])]
              dsimp only [u]
              rw [List.append_assoc, List.getElem?_append_right (by simp [hlen_t]),
                  List.length_reverse, hlen_t, Nat.sub_self]; rfl
            have hprev_ne0 : ([0, 0] ++ R r ++ [0] ++ ((R r).take t).dropLast)[a.length + t - 1]? ≠ some 0 := by
              rw [← hab, List.append_assoc, List.getElem?_append_right (by omega),
                  show a.length + t - 1 - a.length = t - 1 by omega,
                  List.getElem?_append_left (by simp [u, hlen_t]; omega)]
              dsimp only [u]
              rw [List.append_assoc, List.getElem?_append_left (by simp [hlen_t]; omega)]
              intro h0
              have hmem : 0 ∈ ((R r).take t).reverse := List.mem_of_getElem? h0
              rw [List.mem_reverse] at hmem
              exact hno0 (List.mem_of_mem_take hmem)
            have hidx_lt : a.length + t < ([0, 0] ++ R r ++ [0] ++ ((R r).take t).dropLast).length := by
              have := congrArg List.length hab; simp [u, hlen_t] at this ⊢; omega
            have hidx_eq : a.length + t = 2 + (R r).length := by
              by_contra hne_idx
              rcases lt_or_gt_of_ne hne_idx with hlt | hgt
              · rcases (show a.length + t = 1 ∨ 2 ≤ a.length + t by omega) with heq1 | hge2
                · rw [show a.length + t - 1 = 0 by omega] at hprev_ne0
                  exact hprev_ne0 rfl
                · rw [List.getElem?_append_left (by simp; omega),
                      List.getElem?_append_left (by simp; omega),
                      List.getElem?_append_right (by simp; omega)] at h0_at
                  exact hno0 (List.mem_of_getElem? h0_at)
              · rw [List.getElem?_append_right (by simp; omega)] at h0_at
                exact hno0 (List.mem_of_mem_take (List.mem_of_mem_dropLast (List.mem_of_getElem? h0_at)))
            have hlen := congrArg List.length hab
            simp only [u, List.length_append, List.length_reverse, hlen_t, List.length_cons,
                List.length_nil, List.length_dropLast] at hlen
            omega
      -- Now append [0] and [0] to [0, 0] ++ R r ++ [0] ++ R r!
      have hmid0 : IsRich ([0, 0] ++ R r ++ [0] ++ R r ++ [0]) := by
        refine hmid.append_singleton ([0] ++ R r ++ [0] ++ R r ++ [0]) (by simp)
          (by
            have hP := Ptop_isPal hr
            simpa [Ptop, List.append_assoc] using isPal_append_reverse [0] (Ptop r) hP)
          ⟨[0], by simp [List.append_assoc]⟩ ?_
        rintro ⟨s, t, hst⟩
        have hlen := congrArg List.length hst
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen
        have h0_at : ([0, 0] ++ R r ++ [0] ++ R r)[s.length + 2 * (R r).length + 2]? = some 0 := by
          rw [← hst, List.append_assoc, List.getElem?_append_right (by omega),
              show s.length + 2 * (R r).length + 2 - s.length = 2 * (R r).length + 2 by omega,
              List.getElem?_append_left (by simp; omega),
              List.getElem?_append_right (by simp; omega)]
          have : 2 * (R r).length + 2 - ([0] ++ R r ++ [0] ++ R r).length = 0 := by simp; omega
          rw [this]; rfl
        have hge : ([0, 0] ++ R r ++ [0]).length ≤ s.length + 2 * (R r).length + 2 := by
          simp; have := R_length_ge_sixteen hr; omega
        rw [List.getElem?_append_right hge] at h0_at
        exact hno0 (List.mem_of_getElem? h0_at)
      have hmid00 : IsRich (([0, 0] ++ R r ++ [0] ++ R r ++ [0]) ++ [0]) := by
        refine hmid0.append_singleton ([0, 0] ++ R r ++ [0] ++ R r ++ [0, 0]) (by simp)
          (by
            have hP := Ptop_isPal hr
            simpa [Ptop, List.append_assoc] using isPal_append_reverse [0, 0] (Ptop r) hP)
          ⟨[], by simp [List.append_assoc]⟩ ?_
        rintro ⟨s, t, hst⟩
        have hlen := congrArg List.length hst
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen
        omega
      simpa [F, M_lt_k (show 2 * r < 2 * r + 1 by omega), Pext_top, Ptop, List.append_assoc] using hmid00
    by_cases h2 : n = 2 * r
    · subst h2; exact hF_top_rich
    · have h3 : n = 2 * r + 1 := by omega
      subst h3
      -- F r (2r + 1) = F r (2r) ++ Ptop r ++ [0, 0]
      have hPtop_no00 : ¬ ([0, 0] <:+: Ptop r) := by
        have := Pext_no_zero_zero (j := 2 * r) hr; rwa [Pext_top] at this
      have hPtop_pal : IsPal (Ptop r) := Ptop_isPal hr
      have hPtop_first : (Ptop r)[0]'(by have := Pext_length_pos (j := 2 * r) hr; rwa [Pext_top] at this) = 1 := by
        have := Pext_getElem_zero (j := 2 * r) hr; simpa [Pext_top] using this
      have hmid : IsRich (F r (2 * r) ++ Ptop r) := by
        rw [isRich_iff_hasUniPalSuffix]
        have hbase := (isRich_iff_hasUniPalSuffix _).mp hF_top_rich
        intro m hm1 hmle
        by_cases hle0 : m ≤ (F r (2 * r)).length
        · rw [List.take_append_of_le_length hle0]
          exact hbase m hm1 hle0
        · set t := m - (F r (2 * r)).length
          have ht1 : 1 ≤ t := by omega
          have htle : t ≤ (Ptop r).length := by simp at hmle; omega
          rw [List.take_append, List.take_of_length_le (by omega)]
          let u := ((Ptop r).take t).reverse ++ [0, 0] ++ (Ptop r).take t
          refine ⟨u, by simp [u], ?_, ?_, ?_⟩
          · simpa [u, List.append_assoc] using isPal_append_reverse ((Ptop r).take t).reverse [0, 0] rfl |> fun h => by
              simpa [List.reverse_reverse] using h
          · refine ⟨[0, 0] ++ (Ptop r).take ((Ptop r).length - t), ?_⟩
            have hrev : ((Ptop r).take t).reverse = (Ptop r).drop ((Ptop r).length - t) := by
              have h1 : ((Ptop r).take t).reverse = ((Ptop r).reverse.take t).reverse := by rw [hPtop_pal]
              rw [h1, List.reverse_take, List.reverse_reverse, List.length_reverse]
            have hF_eq : F r (2 * r) = [0, 0] ++ Ptop r ++ [0, 0] := by
              unfold F; rw [M_lt_k (by omega), Pext_top]
            have ht_eq : t = m - ([0, 0] ++ Ptop r ++ [0, 0]).length := by simp [t, hF_eq]
            rw [hF_eq, ← ht_eq]
            simp only [u, hrev, ← List.append_assoc]
            rw [List.append_assoc [0, 0], List.take_append_drop]
          · rintro ⟨a, b, hab⟩
            have hne_t : (Ptop r).take t ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
            rw [List.dropLast_append_of_ne_nil hne_t] at hab
            have hlen_t : ((Ptop r).take t).length = t := List.length_take_of_le htle
            have hF_eq : F r (2 * r) = [0, 0] ++ Ptop r ++ [0, 0] := by
              unfold F; rw [M_lt_k (by omega), Pext_top]
            rw [hF_eq] at hab
            have h00_0 : ([0, 0] ++ Ptop r ++ [0, 0] ++ ((Ptop r).take t).dropLast)[a.length + t]? = some 0 := by
              rw [← hab, List.append_assoc, List.getElem?_append_right (by omega),
                  show a.length + t - a.length = t by omega,
                  List.getElem?_append_left (by simp [u, hlen_t])]
              dsimp only [u]
              rw [List.append_assoc, List.getElem?_append_right (by simp [hlen_t]),
                  List.length_reverse, hlen_t, Nat.sub_self]; rfl
            have h00_1 : ([0, 0] ++ Ptop r ++ [0, 0] ++ ((Ptop r).take t).dropLast)[a.length + t + 1]? = some 0 := by
              rw [← hab, List.append_assoc, List.getElem?_append_right (by omega),
                  show a.length + t + 1 - a.length = t + 1 by omega,
                  List.getElem?_append_left (by simp [u, hlen_t])]
              dsimp only [u]
              rw [List.append_assoc, List.getElem?_append_right (by simp [hlen_t]),
                  List.length_reverse, hlen_t, show t + 1 - t = 1 by omega]; rfl
            have hidx_pos : 1 ≤ a.length + t := by omega
            have hidx_lt : a.length + t + 1 < ([0, 0] ++ Ptop r ++ [0, 0] ++ ((Ptop r).take t).dropLast).length := by
              have := congrArg List.length hab; simp [u, hlen_t] at this ⊢; omega
            have hidx_eq : a.length + t = 2 + (Ptop r).length := by
              by_contra hne_idx
              rcases lt_or_gt_of_ne hne_idx with hlt | hgt
              · rcases (show a.length + t = 1 ∨ 2 ≤ a.length + t ∧ a.length + t + 1 < 2 + (Ptop r).length ∨
                    a.length + t + 1 = 2 + (Ptop r).length by omega) with heq1 | ⟨hge2, hlt2⟩ | heq_end
                · rw [heq1] at h00_1
                  have h1 : ([0, 0] ++ Ptop r ++ [0, 0] ++ ((Ptop r).take t).dropLast)[2]? = some 1 := by
                    simp only [List.append_assoc]
                    rw [List.getElem?_append_right (by simp),
                        show 2 - ([0, 0] : List ℕ).length = 0 by rfl,
                        List.getElem?_append_left (by have := Pext_length_pos (j := 2 * r) hr; rwa [Pext_top] at this),
                        List.getElem?_eq_getElem (by have := Pext_length_pos (j := 2 * r) hr; rwa [Pext_top] at this),
                        hPtop_first]
                  rw [h1] at h00_1; simp at h00_1
                · apply hPtop_no00
                  have hp0 : (Ptop r)[a.length + t - 2]? = some 0 := by
                    rw [List.getElem?_append_left (by simp; omega),
                        List.getElem?_append_left (by simp; omega),
                        List.getElem?_append_right (by simp; omega)] at h00_0
                    simpa using h00_0
                  have hp1 : (Ptop r)[a.length + t - 2 + 1]? = some 0 := by
                    rw [List.getElem?_append_left (by simp; omega),
                        List.getElem?_append_left (by simp; omega),
                        List.getElem?_append_right (by simp; omega)] at h00_1
                    simpa [show a.length + t + 1 - 2 = a.length + t - 2 + 1 by omega] using h00_1
                  refine ⟨(Ptop r).take (a.length + t - 2), (Ptop r).drop (a.length + t - 2 + 2), ?_⟩
                  have h2 : ((Ptop r).drop (a.length + t - 2)).take 2 = [0, 0] := by
                    apply List.ext_getElem?
                    intro j
                    rcases (show j = 0 ∨ j = 1 ∨ 2 ≤ j by omega) with rfl | rfl | hge
                    · simpa [List.getElem?_take_of_lt (show 0 < 2 by omega), List.getElem?_drop] using hp0
                    · simpa [List.getElem?_take_of_lt (show 1 < 2 by omega), List.getElem?_drop] using hp1
                    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
                  calc (Ptop r).take (a.length + t - 2) ++ [0, 0] ++ (Ptop r).drop (a.length + t - 2 + 2)
                      = (Ptop r).take (a.length + t - 2) ++ ((Ptop r).drop (a.length + t - 2)).take 2 ++
                          (Ptop r).drop (a.length + t - 2 + 2) := by rw [h2]
                    _ = (Ptop r).take (a.length + t - 2 + 2) ++ (Ptop r).drop (a.length + t - 2 + 2) := by
                          rw [List.take_add]
                    _ = Ptop r := List.take_append_drop _ _
                · have hp_last : (Ptop r)[(Ptop r).length - 1]? = some 0 := by
                    rw [List.getElem?_append_left (by simp; omega),
                        List.getElem?_append_left (by simp; omega),
                        List.getElem?_append_right (by simp; omega)] at h00_0
                    simpa [show a.length + t - 2 = (Ptop r).length - 1 by omega] using h00_0
                  have hlen_p : 0 < (Ptop r).length := by
                    have := Pext_length_pos (j := 2 * r) hr; rwa [Pext_top] at this
                  have hsym := pal_getElem?_symm hPtop_pal hlen_p
                  simp only [Nat.sub_zero] at hsym
                  rw [← hsym, List.getElem?_eq_getElem hlen_p, hPtop_first] at hp_last
                  simp at hp_last
              · rcases (show a.length + t = 3 + (Ptop r).length ∨ 4 + (Ptop r).length ≤ a.length + t by omega) with
                  heq3 | hge4
                · rw [heq3] at h00_1
                  rw [List.getElem?_append_right (by simp; omega)] at h00_1
                  have hsub : 3 + (Ptop r).length + 1 - ([0, 0] ++ Ptop r ++ [0, 0]).length = 0 := by simp; omega
                  rw [hsub] at h00_1
                  have hlen_p : 0 < (Ptop r).length := by
                    have := Pext_length_pos (j := 2 * r) hr; rwa [Pext_top] at this
                  have h0_take : (((Ptop r).take t).dropLast)[0]? = (Ptop r)[0]? := by
                    have hlt_dl : 0 < (((Ptop r).take t).dropLast).length := by
                      by_contra h0; rw [List.getElem?_eq_none (by omega)] at h00_1; simp at h00_1
                    rw [List.getElem?_eq_getElem hlt_dl, List.getElem_dropLast hlt_dl,
                        List.getElem_take, List.getElem?_eq_getElem hlen_p]
                  rw [h0_take, List.getElem?_eq_getElem hlen_p, hPtop_first] at h00_1
                  simp at h00_1
                · apply hPtop_no00
                  have hdl_in : [0, 0] <:+: ((Ptop r).take t).dropLast := by
                    set off := a.length + t - (4 + (Ptop r).length)
                    have hp0 : (((Ptop r).take t).dropLast)[off]? = some 0 := by
                      rw [List.getElem?_append_right (by simp; omega)] at h00_0
                      have hsub : a.length + t - ([0, 0] ++ Ptop r ++ [0, 0]).length = off := by simp [off]; omega
                      rwa [hsub] at h00_0
                    have hp1 : (((Ptop r).take t).dropLast)[off + 1]? = some 0 := by
                      rw [List.getElem?_append_right (by simp; omega)] at h00_1
                      have hsub : a.length + t + 1 - ([0, 0] ++ Ptop r ++ [0, 0]).length = off + 1 := by
                        simp [off]; omega
                      rw [hsub] at h00_1; exact h00_1
                    refine ⟨(((Ptop r).take t).dropLast).take off, (((Ptop r).take t).dropLast).drop (off + 2), ?_⟩
                    have h2 : ((((Ptop r).take t).dropLast).drop off).take 2 = [0, 0] := by
                      apply List.ext_getElem?
                      intro j
                      rcases (show j = 0 ∨ j = 1 ∨ 2 ≤ j by omega) with rfl | rfl | hge
                      · simpa [List.getElem?_take_of_lt (show 0 < 2 by omega), List.getElem?_drop] using hp0
                      · simpa [List.getElem?_take_of_lt (show 1 < 2 by omega), List.getElem?_drop] using hp1
                      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
                    calc _ = _ ++ ((((Ptop r).take t).dropLast).drop off).take 2 ++ _ := by rw [h2]
                      _ = (((Ptop r).take t).dropLast).take (off + 2) ++ _ := by rw [List.take_add]
                      _ = _ := List.take_append_drop _ _
                  exact hdl_in.trans ((List.dropLast_prefix _).trans (List.take_prefix _ _)).isInfix
            have hlen := congrArg List.length hab
            simp only [u, List.length_append, List.length_reverse, hlen_t, List.length_cons,
                List.length_nil, List.length_dropLast] at hlen
            omega
      have hmid0 : IsRich (F r (2 * r) ++ Ptop r ++ [0]) := by
        have hF_eq : F r (2 * r) = [0, 0] ++ Ptop r ++ [0, 0] := by
          unfold F; rw [M_lt_k (by omega), Pext_top]
        refine hmid.append_singleton ([0] ++ Ptop r ++ [0, 0] ++ Ptop r ++ [0]) (by simp)
          (by simpa [Ptop2, List.append_assoc] using isPal_append_reverse [0] (Ptop2 r) (Ptop2_isPal hr))
          ⟨[0], by rw [hF_eq]; simp [List.append_assoc]⟩ ?_
        rintro ⟨s, t, hst⟩
        rw [hF_eq] at hst
        have hlen := congrArg List.length hst
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen
        have hs0 : s = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hs0
        have hget := congrArg (fun l => l[1]?) hst
        have hlen_p : 0 < (Ptop r).length := by have := Pext_length_pos (j := 2 * r) hr; rwa [Pext_top] at this
        simp only [List.nil_append, List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero, List.append_assoc] at hget
        rw [List.getElem?_append_left hlen_p, List.getElem?_eq_getElem hlen_p, hPtop_first] at hget
        simp at hget
      have hmid00 : IsRich ((F r (2 * r) ++ Ptop r ++ [0]) ++ [0]) := by
        have hF_eq : F r (2 * r) = [0, 0] ++ Ptop r ++ [0, 0] := by
          unfold F; rw [M_lt_k (by omega), Pext_top]
        refine hmid0.append_singleton (F r (2 * r + 1)) (by unfold F; simp)
          (F_isPal hr (2 * r + 1))
          ⟨[], by rw [hF_eq]; unfold F; rw [M_eq_k]; simp [Ptop2, List.append_assoc]⟩ ?_
        rintro ⟨s, t, hst⟩
        have hlen := congrArg List.length hst
        have hlenF : (F r (2 * r + 1)).length = (F r (2 * r) ++ Ptop r ++ [0]).length + 1 := by
          unfold F; rw [M_eq_k, M_lt_k (by omega), Pext_top]; simp [Ptop2]; omega
        simp only [List.length_append] at hlen hlenF
        omega
      have hEq : F r (2 * r + 1) = (F r (2 * r) ++ Ptop r ++ [0]) ++ [0] := by
        unfold F; rw [M_eq_k, M_lt_k (by omega), Pext_top]; simp [Ptop2, List.append_assoc]
      rw [hEq]; exact hmid00

/-- Helper: locate an index `i < (expandWord w).length` inside `w`. -/
lemma expandWord_locate {k : ℕ} {hk : 1 ≤ k} (w : List (Sym k)) {i : ℕ}
    (hi : i < (expandWord k hk w).length) :
    ∃ (p : ℕ) (hp : p < w.length) (d : ℕ) (hd : d < (expandSym k hk (w[p]'hp)).length),
      i = (expandWord k hk (w.take p)).length + d ∧
      (expandWord k hk w)[i]? = some ((expandSym k hk (w[p]'hp))[d]'hd) := by
  induction w generalizing i with
  | nil => simp [expandWord] at hi
  | cons x xs ih =>
    by_cases h1 : i < (expandSym k hk x).length
    · exact ⟨0, by simp, i, h1, by simp [expandWord], by
        simp [expandWord, List.getElem?_append_left h1, List.getElem?_eq_getElem h1]⟩
    · rcases ih (i := i - (expandSym k hk x).length) (by
        simp only [expandWord, List.flatMap_cons, List.length_append] at hi ⊢; omega) with
        ⟨p', hp', d, hd, hpos', hg'⟩
      refine ⟨p' + 1, by simp; omega, d, hd, ?_, ?_⟩
      · simp only [expandWord, List.take_succ_cons, List.flatMap_cons, List.length_append] at hpos' ⊢
        omega
      · simp only [expandWord, List.flatMap_cons, List.getElem?_append_right (show (expandSym k hk x).length ≤ i by omega)]
        exact hg'

/-- Shared reflection helper: for `n ≥ 2 * r + 2`, if `(mid.take t).reverse` is a suffix of
    `F r (n - 1) ++ (M r (n - 1 - (2 * r + 1))).map (tau r)`, then
    `(mid.take t).reverse ++ F r (n - 1) ++ mid.take t` is a unioccurrent palindromic suffix
    of `F r n ++ mid.take t`. -/
lemma F_reflect_suffix {r n : ℕ} (hr : 2 ≤ r) (hn1 : 2 * r + 2 ≤ n)
    {t : ℕ} (ht1 : 1 ≤ t) (htle : t ≤ ((M r (n - (2 * r + 1))).map (tau r)).length)
    (hsuf : (((M r (n - (2 * r + 1))).map (tau r)).take t).reverse <:+
      F r (n - 1) ++ (M r (n - 1 - (2 * r + 1))).map (tau r)) :
    ∃ u, u ≠ [] ∧ IsPal u ∧ u <:+ F r n ++ ((M r (n - (2 * r + 1))).map (tau r)).take t ∧
      ¬ (u <:+: (F r n ++ ((M r (n - (2 * r + 1))).map (tau r)).take t).dropLast) := by
  let mid := (M r (n - (2 * r + 1))).map (tau r)
  let u := (mid.take t).reverse ++ F r (n - 1) ++ mid.take t
  refine ⟨u, by simp [u, F], ?_, ?_, ?_⟩
  · simpa [u, List.append_assoc, List.reverse_reverse] using
      isPal_append_reverse (mid.take t).reverse (F r (n - 1)) (F_isPal hr (n - 1))
  · rcases hsuf with ⟨pref, hpref⟩
    refine ⟨pref, ?_⟩
    have hFn_eq : F r n = F r (n - 1) ++ (M r (n - 1 - (2 * r + 1))).map (tau r) ++ F r (n - 1) := by
      have := M_succ_ge_k (r := r) (n := n - 1) (by omega)
      rw [show n - 1 + 1 = n by omega] at this
      unfold F; rw [this]; simp [List.append_assoc]
    rw [hFn_eq, ← hpref]
    simp [u, mid, List.append_assoc]
  · rintro ⟨a, b, hab⟩
    have hne_t : mid.take t ≠ [] := List.ne_nil_of_length_pos (by rw [List.length_take_of_le htle]; omega)
    rw [List.dropLast_append_of_ne_nil hne_t] at hab
    have hlen_t : (mid.take t).length = t := List.length_take_of_le htle
    have hlen_ab : a.length + t + (F r (n - 1)).length + t + b.length = (F r n).length + t - 1 := by
      have := congrArg List.length hab
      simp only [u, List.length_append, List.length_reverse, hlen_t, List.length_dropLast] at this
      omega
    have htake_F : (F r n ++ (mid.take t).dropLast).take (F r n).length = F r n := List.take_left
    have h1 := congrArg (List.take (F r n).length) hab
    rw [htake_F] at h1
    have hpre_end : (a ++ (mid.take t).reverse ++ F r (n - 1)).length ≤ (F r n).length := by
      simp only [List.length_append, List.length_reverse, hlen_t]; omega
    have h2 : (a ++ u ++ b).take (F r n).length =
        (a ++ (mid.take t).reverse) ++ F r (n - 1) ++
          (mid.take t ++ b).take ((F r n).length - (a ++ (mid.take t).reverse ++ F r (n - 1)).length) := by
      have hrew : a ++ u ++ b = (a ++ (mid.take t).reverse ++ F r (n - 1)) ++ (mid.take t ++ b) := by
        simp [u, List.append_assoc]
      rw [hrew, List.take_append, List.take_of_length_le hpre_end]
    rw [h2] at h1
    rcases F_pred_no_interior_occ hr hn1 h1 with hpre0 | hsuf0
    · have hlen0 := congrArg List.length hpre0
      simp only [List.length_append, List.length_reverse, hlen_t, List.length_nil] at hlen0
      omega
    · have hlen_s := congrArg List.length hsuf0
      have hlen_tb : (F r n).length - (a ++ (mid.take t).reverse ++ F r (n - 1)).length ≤ (mid.take t ++ b).length := by
        simp only [List.length_append, List.length_reverse, hlen_t]; omega
      rw [List.length_take_of_le hlen_tb] at hlen_s
      simp only [List.length_append, List.length_reverse, hlen_t, List.length_nil] at hlen_s
      omega

/-- Case E sublemma 1: `[0] ++ P r j ++ [0]` does not occur in `F r (2k + 1 + j)` for `j < 2r - 1`. -/
lemma F_no_0P0 {r j : ℕ} (hr : 2 ≤ r) (hj : j < 2 * r - 1) :
    ¬ ([0] ++ P r j ++ [0] <:+: F r (2 * (2 * r + 1) + 1 + j)) := by
  intro hc_Fn
  set k := 2 * r + 1
  have hk : 1 ≤ k := by omega
  have hP_no0 : 0 ∉ P r j := fun h => by have := P_mem_bounds hr (by omega) h; omega
  have hFn_rb : F r (2 * k + 1 + j) = renderBlocks r (expandWord k hk (sigmaIter k hk (k + 1 + j) [.A])) ++ [0, 0] := by
    rw [← piWord_eq_renderBlocks, piWord_sigmaIter_A_F r (k + 1 + j), show 2 * r + 1 + (k + 1 + j) = 2 * k + 1 + j by omega]
  rw [hFn_rb] at hc_Fn
  have hc_no00 : ¬ ([0, 0] <:+: [0] ++ P r j ++ [0]) := by
    rintro ⟨s, u', hsu⟩
    have hlen := congrArg List.length hsu
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    have hP_pos := P_length_pos hr (show j < 2 * r by omega)
    by_cases hs0 : s.length = 0
    · have hget := congrArg (fun l => l[1]?) hsu
      have hs : s = [] := List.eq_nil_of_length_eq_zero hs0
      subst hs; simp only [List.nil_append, List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero] at hget
      rw [List.getElem?_append_left hP_pos] at hget
      exact hP_no0 (List.mem_of_getElem? hget.symm)
    · have hget := congrArg (fun l => l[s.length]?) hsu
      have hl : (s ++ [0, 0] ++ u')[s.length]? = some 0 := by
        rw [List.append_assoc, List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
      rw [hl, List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp; omega)] at hget
      exact hP_no0 (List.mem_of_getElem? hget.symm)
  rcases factor_no_zero_zero_in_block hr hc_Fn hc_no00 with hle1 | ⟨b, hb_mem, hsub⟩
  · simp at hle1
  · have h1_in : 1 ∈ blockWord r b := by
      have hmem1 : 1 ∈ [0] ++ P r j ++ [0] := by
        have := P_getElem_zero hr (show j < 2 * r by omega)
        have h := List.getElem_mem (P_length_pos hr (show j < 2 * r by omega))
        rw [this] at h; simp [h]
      have h := hsub.subset hmem1
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with (h0 | hb') | h0
      · omega
      · exact hb'
      · omega
    have hb1 : b.1 = false := by
      cases h1 : b.1 with
      | false => rfl
      | true =>
        exfalso; unfold blockWord at h1_in; simp [h1] at h1_in
        rcases h1_in with ⟨a, ha, htau⟩
        have hlt := Pext_mem_lt hr ha
        unfold tau at htau; split_ifs at htau <;> omega
    unfold expandWord at hb_mem; rw [List.mem_flatMap] at hb_mem
    rcases hb_mem with ⟨x, hx_mem, hb_x⟩
    have hbounds := sigmaIter_A_mem_bounds k hk (k + 1 + j)
    cases x with
    | B => simp [expandSym] at hb_x; rcases hb_x with rfl | rfl <;> simp at hb1
    | beta i => simp [expandSym] at hb_x; rw [hb_x] at hb1; simp at hb1
    | alpha i =>
      have hi_lt : i.val < j := by have := hbounds.2.2 i hx_mem; omega
      simp [expandSym] at hb_x; rw [hb_x] at hsub
      have hle := hsub.length_le
      unfold blockWord at hle
      simp only [Bool.false_eq_true, ↓reduceIte, Pext_lt (show i.val < 2 * r by omega),
          List.length_append, List.length_cons, List.length_nil] at hle
      have hlt_P := Pext_length_strictMono hr hi_lt (show j < 2 * r + 1 by omega)
      rw [Pext_lt (by omega), Pext_lt (by omega)] at hlt_P
      omega
    | A =>
      simp [expandSym] at hb_x
      have hb_eq : b = (false, ⟨2 * r, by omega⟩) := by rcases hb_x with rfl | rfl <;> rfl
      rw [hb_eq] at hsub
      have hbw : [0] ++ blockWord r (false, ⟨2 * r, by omega⟩) ++ [0] =
          [0] ++ R r ++ [0] ++ R r ++ [0] := by
        unfold blockWord; simp [Pext_top, Ptop, List.append_assoc]
      rw [hbw] at hsub
      have hP_lt_R : (P r j).length < (R r).length := by
        have := Pext_length_strictMono hr (show j < 2 * r - 1 by omega) (by omega)
        rw [Pext_lt (by omega), Pext_lt (by omega), P_last hr] at this; exact this
      have hR_no0 : 0 ∉ R r := fun h => by have := R_mem_bounds hr h; omega
      rcases hsub with ⟨s, u', hsu⟩
      have h0_1 : ([0] ++ R r ++ [0] ++ R r ++ [0])[s.length]? = some 0 := by
        rw [← hsu, List.append_assoc, List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
      have h0_2 : ([0] ++ R r ++ [0] ++ R r ++ [0])[s.length + (P r j).length + 1]? = some 0 := by
        rw [← hsu, List.append_assoc, List.getElem?_append_right (by omega),
            show s.length + (P r j).length + 1 - s.length = (P r j).length + 1 by omega,
            List.getElem?_append_left (by simp),
            List.getElem?_append_right (by simp)]
        have hsub0 : (P r j).length + 1 - ([0] ++ P r j).length = 0 := by simp
        rw [hsub0]; rfl
      have hzero_locs : ∀ q, ([0] ++ R r ++ [0] ++ R r ++ [0])[q]? = some 0 →
          q = 0 ∨ q = (R r).length + 1 ∨ q = 2 * (R r).length + 2 := by
        intro q hq
        by_contra hne
        have hq_lt : q < ([0] ++ R r ++ [0] ++ R r ++ [0]).length := by
          by_contra hge; rw [List.getElem?_eq_none (by omega)] at hq; simp at hq
        simp only [List.length_append, List.length_cons, List.length_nil] at hq_lt
        rcases (show (1 ≤ q ∧ q < 1 + (R r).length) ∨
            (2 + (R r).length ≤ q ∧ q < 2 + 2 * (R r).length) by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega),
              List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp; omega)] at hq
          exact hR_no0 (List.mem_of_getElem? hq)
        · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp; omega)] at hq
          exact hR_no0 (List.mem_of_getElem? hq)
      rcases hzero_locs _ h0_1 with h1 | h1 | h1 <;>
        rcases hzero_locs _ h0_2 with h2 | h2 | h2 <;> omega

/-- Case E sublemma 2: `[0, 0] ++ R r ++ [0, 0]` does not occur in `F r (2k + 1 + (2r - 1))`. -/
lemma F_no_00R00 {r : ℕ} (hr : 2 ≤ r) :
    ¬ ([0, 0] ++ R r ++ [0, 0] <:+: F r (2 * (2 * r + 1) + 1 + (2 * r - 1))) := by
  intro hc_Fn
  set k := 2 * r + 1
  have hk : 1 ≤ k := by omega
  have hFn_rb : F r (2 * k + 1 + (2 * r - 1)) =
      renderBlocks r (expandWord k hk (sigmaIter k hk (2 * k - 1) [.A])) ++ [0, 0] := by
    rw [← piWord_eq_renderBlocks, piWord_sigmaIter_A_F r (2 * k - 1),
        show 2 * r + 1 + (2 * k - 1) = 2 * k + 1 + (2 * r - 1) by omega]
  rw [hFn_rb] at hc_Fn
  rcases hc_Fn with ⟨s, u', hsu⟩
  have hrb_one : [0, 0] ++ R r ++ [0, 0] = renderBlocks r [(false, ⟨2 * r - 1, by omega⟩)] ++ [0, 0] := by
    simp [renderBlocks, blockWord, Pext_lt (show 2 * r - 1 < 2 * r by omega), P_last hr]
  rw [hrb_one] at hsu
  rcases infix_renderBlocks_parse hr hsu with ⟨idx, _, _, htake⟩
  simp only [List.length_singleton] at htake
  have hmem_b : (false, ⟨2 * r - 1, by omega⟩) ∈ expandWord k hk (sigmaIter k hk (2 * k - 1) [.A]) := by
    have h1 : (false, ⟨2 * r - 1, by omega⟩) ∈ ((expandWord k hk (sigmaIter k hk (2 * k - 1) [.A])).drop idx).take 1 := by
      rw [htake]; simp
    exact List.mem_of_mem_drop (List.mem_of_mem_take h1)
  unfold expandWord at hmem_b; rw [List.mem_flatMap] at hmem_b
  rcases hmem_b with ⟨x, hx_mem, hbx⟩
  have hbounds := sigmaIter_A_mem_bounds k hk (2 * k - 1)
  cases x with
  | A => simp [expandSym, Prod.mk.injEq, Fin.ext_iff, k] at hbx; omega
  | B => simp [expandSym] at hbx
  | beta i => simp [expandSym] at hbx
  | alpha i =>
    simp [expandSym, Prod.mk.injEq, Fin.ext_iff] at hbx
    have := hbounds.2.2 i hx_mem; omega

/-- Case E sublemma 3: `[r + 1, 0, 0] ++ Ptop r ++ [0, 0, r + 1]` does not occur in `F r (2k + 1 + 2r)`. -/
lemma F_no_r100Ptop00r1 {r : ℕ} (hr : 2 ≤ r) :
    ¬ ([r + 1, 0, 0] ++ Ptop r ++ [0, 0, r + 1] <:+: F r (2 * (2 * r + 1) + 1 + 2 * r)) := by
  intro hc_Fn
  set k := 2 * r + 1
  have hk : 1 ≤ k := by omega
  have hFn_rb : F r (2 * k + 1 + 2 * r) =
      renderBlocks r (expandWord k hk (sigmaIter k hk (2 * k) [.A])) ++ [0, 0] := by
    rw [← piWord_eq_renderBlocks, piWord_sigmaIter_A_F r (2 * k),
        show 2 * r + 1 + 2 * k = 2 * k + 1 + 2 * r by omega]
  have hrb_one : [0, 0] ++ Ptop r ++ [0, 0] = renderBlocks r [(false, ⟨2 * r, by omega⟩)] ++ [0, 0] := by
    simp [renderBlocks, blockWord, Pext_top]
  rcases hc_Fn with ⟨s, u', hsu⟩
  have hsu' : (s ++ [r + 1]) ++ (renderBlocks r [(false, ⟨2 * r, by omega⟩)] ++ [0, 0]) ++
      ([r + 1] ++ u') = renderBlocks r (expandWord k hk (sigmaIter k hk (2 * k) [.A])) ++ [0, 0] := by
    rw [← hFn_rb, ← hsu, ← hrb_one]; simp [List.append_assoc]
  rcases infix_renderBlocks_parse hr hsu' with ⟨idx', _, hpos_idx', htake_idx'⟩
  simp only [List.length_singleton] at htake_idx'
  set z2k := sigmaIter k hk (2 * k) [.A]
  set bs2k := expandWord k hk z2k
  have hidx'_lt : idx' < bs2k.length := by
    by_contra hge
    have hle : bs2k.length ≤ idx' := by omega
    have : (bs2k.drop idx').take 1 = [] := by rw [List.drop_eq_nil_of_le hle]; rfl
    rw [this] at htake_idx'; simp at htake_idx'
  have hno_alast : Sym.alpha ⟨2 * r, by omega⟩ ∉ z2k := fun h => by
    have := (sigmaIter_A_mem_bounds k hk (2 * k)).2.2 ⟨2 * r, by omega⟩ h; simp at this; omega
  rcases expandWord_locate z2k hidx'_lt with ⟨p, hp, d, hd, hpos_p, hg_p⟩
  have hbs_idx' : bs2k[idx']'hidx'_lt = (false, ⟨2 * r, by omega⟩) := by
    have h1 : (bs2k.drop idx').take 1 = [bs2k[idx']'hidx'_lt] := by
      rw [List.drop_eq_getElem_cons hidx'_lt]; rfl
    rw [h1] at htake_idx'; exact (List.cons.inj htake_idx').1
  rw [show expandWord k hk z2k = bs2k from rfl, List.getElem?_eq_getElem hidx'_lt, hbs_idx'] at hg_p
  have heq_p := Option.some.inj hg_p
  have hk1_eq : (⟨k - 1, by omega⟩ : Fin k) = ⟨2 * r, by omega⟩ := Fin.ext (by simp [k])
  have hzp_A : z2k[p]'hp = .A := by
    cases hzp : z2k[p]'hp with
    | A => rfl
    | B =>
      simp only [hzp, expandSym, List.length_cons, List.length_nil] at hd heq_p
      rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl <;> simp at heq_p
    | beta i =>
      simp only [hzp, expandSym, List.length_cons, List.length_nil] at hd heq_p
      have : d = 0 := by omega
      subst this; simp at heq_p
    | alpha i =>
      exfalso
      simp only [hzp, expandSym, List.length_cons, List.length_nil] at hd heq_p
      have : d = 0 := by omega
      subst this; simp at heq_p
      have h2r : 2 * r < k := by omega
      have hi_eq : i = ⟨2 * r, h2r⟩ := Fin.ext (by rw [← heq_p])
      subst hi_eq; exact hno_alast (hzp ▸ List.getElem_mem hp)
  simp only [hzp_A, expandSym, List.length_cons, List.length_nil] at hd
  rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl
  · have hg1 : bs2k[idx' + 1]? = some (false, ⟨2 * r, by omega⟩) := by
      have h := flatMap_getElem?_at (expandSym k hk) z2k hp (d := 1) (by rw [hzp_A]; simp [expandSym])
      change bs2k[(expandWord k hk (z2k.take p)).length + 1]? = _ at h
      rw [show (expandWord k hk (z2k.take p)).length + 1 = idx' + 1 by omega] at h
      simpa [hzp_A, expandSym, hk1_eq] using h
    have hidx'1_lt : idx' + 1 < bs2k.length := by
      by_contra hge; rw [List.getElem?_eq_none (by omega)] at hg1; simp at hg1
    have hbs_next : bs2k[idx' + 1]'hidx'1_lt = (false, ⟨2 * r, by omega⟩) :=
      getElem_of_getElem?_eq_some hidx'1_lt hg1
    have hbp_next : blockPos r bs2k (idx' + 1) = s.length + 1 + 2 + (Ptop r).length := by
      rw [blockPos_succ r hidx'_lt, ← hpos_idx', hbs_idx']
      simp [blockWord, Pext_top]
    have h1_at : (renderBlocks r bs2k ++ [0, 0])[blockPos r bs2k (idx' + 1) + 2]? = some 1 := by
      have hsp : renderBlocks r bs2k = renderBlocks r (bs2k.take (idx' + 1)) ++
          ([0, 0] ++ blockWord r (bs2k[idx' + 1]'hidx'1_lt)) ++ renderBlocks r (bs2k.drop (idx' + 2)) := by
        have h1 : bs2k = bs2k.take (idx' + 1) ++ [bs2k[idx' + 1]'hidx'1_lt] ++ bs2k.drop (idx' + 2) := by
          rw [← List.take_succ_eq_append_getElem hidx'1_lt, List.take_append_drop]
        conv_lhs => rw [h1, renderBlocks_append, renderBlocks_append, renderBlocks_cons, renderBlocks_nil]
        simp [List.append_assoc]
      rw [hsp]; simp only [List.append_assoc]
      rw [List.getElem?_append_right (by unfold blockPos; omega)]
      have hsub : blockPos r bs2k (idx' + 1) + 2 - (renderBlocks r (bs2k.take (idx' + 1))).length = 2 := by
        unfold blockPos; omega
      rw [hsub]; simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ]
      rw [List.getElem?_append_left (blockWord_length_pos hr _),
          List.getElem?_eq_getElem (blockWord_length_pos hr _), blockWord_getElem_zero hr, hbs_next]; rfl
    have hr1_at : (renderBlocks r bs2k ++ [0, 0])[blockPos r bs2k (idx' + 1) + 2]? = some (r + 1) := by
      rw [← hsu', hbp_next, List.append_assoc, List.getElem?_append_right (by simp; omega)]
      have hsub : s.length + 1 + 2 + (Ptop r).length + 2 - (s ++ [r + 1]).length =
          (renderBlocks r [(false, ⟨2 * r, by omega⟩)] ++ [0, 0]).length := by
        rw [← hrb_one]; simp; omega
      rw [hsub, List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
    rw [h1_at] at hr1_at; simp at hr1_at; omega
  · have hidx'_pos : 0 < idx' := by omega
    have hlt1 : idx' - 1 < bs2k.length := by omega
    have hg0 : bs2k[idx' - 1]? = some (false, ⟨2 * r, by omega⟩) := by
      have h := flatMap_getElem?_at (expandSym k hk) z2k hp (d := 0) (by rw [hzp_A]; simp [expandSym])
      change bs2k[(expandWord k hk (z2k.take p)).length + 0]? = _ at h
      rw [show (expandWord k hk (z2k.take p)).length + 0 = idx' - 1 by omega] at h
      simpa [hzp_A, expandSym, hk1_eq] using h
    have hbs_prev : bs2k[idx' - 1]'hlt1 = (false, ⟨2 * r, by omega⟩) :=
      getElem_of_getElem?_eq_some hlt1 hg0
    have h1_at : (renderBlocks r bs2k ++ [0, 0])[blockPos r bs2k idx' - 1]? = some 1 := by
      have hsp : renderBlocks r bs2k = renderBlocks r (bs2k.take (idx' - 1)) ++
          ([0, 0] ++ blockWord r (bs2k[idx' - 1]'hlt1)) ++ renderBlocks r (bs2k.drop idx') := by
        have h1 : bs2k = bs2k.take (idx' - 1) ++ [bs2k[idx' - 1]'hlt1] ++ bs2k.drop idx' := by
          have h := List.take_append_drop ((idx' - 1) + 1) bs2k
          rw [List.take_succ_eq_append_getElem hlt1, show idx' - 1 + 1 = idx' by omega] at h
          exact h.symm
        conv_lhs => rw [h1, renderBlocks_append, renderBlocks_append, renderBlocks_cons, renderBlocks_nil]
        simp [List.append_assoc]
      have hbp_s : blockPos r bs2k idx' = (renderBlocks r (bs2k.take (idx' - 1))).length + 2 +
          (blockWord r (bs2k[idx' - 1]'hlt1)).length := by
        have h := blockPos_succ r hlt1; rw [show idx' - 1 + 1 = idx' by omega] at h; unfold blockPos at h; exact h
      rw [hsp]; simp only [List.append_assoc]
      rw [List.getElem?_append_right (by have := blockWord_length_pos hr (bs2k[idx' - 1]'hlt1); omega)]
      have hsub : blockPos r bs2k idx' - 1 - (renderBlocks r (bs2k.take (idx' - 1))).length =
          2 + ((blockWord r (bs2k[idx' - 1]'hlt1)).length - 1) := by
        have := blockWord_length_pos hr (bs2k[idx' - 1]'hlt1); omega
      rw [hsub]
      have hstep2 : ∀ (l : List ℕ) (a b m : ℕ), (a :: b :: l)[2 + m]? = l[m]? := by
        intro l a b m; rw [Nat.add_comm]; rfl
      simp only [List.cons_append, List.nil_append]
      rw [hstep2, List.getElem?_append_left (by have := blockWord_length_pos hr (bs2k[idx' - 1]'hlt1); omega)]
      have hpal_b : IsPal (blockWord r (bs2k[idx' - 1]'hlt1)) := by
        rw [hbs_prev]; unfold blockWord; simpa [Pext_top] using Ptop_isPal hr
      have hsym := pal_getElem?_symm hpal_b (blockWord_length_pos hr (bs2k[idx' - 1]'hlt1))
      simp only [Nat.sub_zero] at hsym
      rw [← hsym, List.getElem?_eq_getElem (blockWord_length_pos hr _), blockWord_getElem_zero hr, hbs_prev]; rfl
    have hr1_at : (renderBlocks r bs2k ++ [0, 0])[blockPos r bs2k idx' - 1]? = some (r + 1) := by
      rw [← hsu', ← hpos_idx']
      have hlen_s : (s ++ [r + 1]).length - 1 = s.length := by simp
      rw [hlen_s, List.append_assoc, List.getElem?_append_left (by simp),
          List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
    rw [h1_at] at hr1_at; simp at hr1_at; omega

/-- Case E sublemma 4 (`j ≥ 2r + 1`): centered palindrome `c = w_e.reverse ++ M r j ++ w_e`
    cannot occur in `F r (2k + 1 + j + 1)` with its `F r j` starting strictly before `split_pos - 2`. -/
lemma F_isRich_step_E_jk {r j d_min : ℕ} (hr : 2 ≤ r) (hjk : 2 * r + 1 ≤ j)
    (hd_lt : d_min < 2 * Lval r j) (hd_ge2 : Lval r j + 2 ≤ d_min)
    (hd_ne : ([0, 0] ++ M r j ++ [0, 0] ++ (M r (2 * r + 1 + j)).map (tau r))[d_min]? ≠
      ([0, 0] ++ M r (2 * (2 * r + 1) + j))[d_min]?)
    {pre suf : List ℕ}
    (hc_n1 : pre ++ ((([0, 0] ++ (M r (2 * r + 1 + j)).map (tau r)).take (d_min - Lval r j + 1)).reverse ++
      M r j ++ ([0, 0] ++ (M r (2 * r + 1 + j)).map (tau r)).take (d_min - Lval r j + 1)) ++ suf =
      F r (2 * (2 * r + 1) + 1 + j + 1))
    (hc_start_lt : pre.length + (d_min - Lval r j - 1) <
      (F r (2 * (2 * r + 1) + 1 + j)).length + (M r (2 * r + 1 + j)).length) :
    False := by
  set k := 2 * r + 1
  have hk : 1 ≤ k := by omega
  set n := 2 * k + 1 + j
  set m' := k + j
  set e := d_min - Lval r j + 1
  have he_ge3 : 3 ≤ e := by omega
  have he_lt_m : e ≤ (M r m').length + 2 := by
    have := Lval_shift_k_ge_16 hr j
    rw [show j + (2 * r + 1) = m' by omega] at this
    unfold Lval at this hd_lt hd_ge2; omega
  let w_e := ([0, 0] ++ (M r m').map (tau r)).take e
  have hwe_len : w_e.length = e := List.length_take_of_le (by simp; omega)
  let c := w_e.reverse ++ M r j ++ w_e
  have hc_len : c.length = 2 * e + (M r j).length := by simp [c, hwe_len]; omega
  have hwe_starts00 : w_e = [0, 0] ++ ((M r m').map (tau r)).take (e - 2) := by
    simp only [w_e]
    rw [List.take_append, List.take_of_length_le (by simp; omega)]
    simp
  set c_start := pre.length + (e - 2)
  have hc_start_lt' : c_start < (F r n).length + (M r m').length := by
    have : e - 2 = d_min - Lval r j - 1 := by omega
    rw [← this] at hc_start_lt; exact hc_start_lt
  have hpre_Fj_eq : (pre ++ (((M r m').map (tau r)).take (e - 2)).reverse) ++
      F r j ++
      (((M r m').map (tau r)).take (e - 2) ++ suf) = F r (n + 1) := by
    have hc_sp : c = (((M r m').map (tau r)).take (e - 2)).reverse ++ F r j ++
        ((M r m').map (tau r)).take (e - 2) := by
      simp only [c, F, hwe_starts00, List.reverse_append, List.append_assoc]; rfl
    have hc_n1' : pre ++ c ++ suf = F r (n + 1) := hc_n1
    rw [← hc_n1', hc_sp]; simp [List.append_assoc]
  have hlen_preFj : (pre ++ (((M r m').map (tau r)).take (e - 2)).reverse).length = c_start := by
    simp only [List.length_append, List.length_reverse, List.length_take, List.length_map, c_start]
    rw [min_eq_left (by omega)]
  set d := j - k
  have hFj_rb : F r j = renderBlocks r (expandWord k hk (sigmaIter k hk d [.A])) ++ [0, 0] := by
    rw [← piWord_eq_renderBlocks, piWord_sigmaIter_A_F r d, show 2 * r + 1 + d = j by omega]
  have hFn1_rb : F r (n + 1) = renderBlocks r (expandWord k hk (sigmaIter k hk d (sigmaIter k hk (2 * k + 2) [.A]))) ++ [0, 0] := by
    rw [← sigmaIter_add, ← piWord_eq_renderBlocks, piWord_sigmaIter_A_F r (d + (2 * k + 2)),
        show 2 * r + 1 + (d + (2 * k + 2)) = n + 1 by omega]
  rw [hFj_rb, hFn1_rb] at hpre_Fj_eq
  rcases infix_renderBlocks_parse hr hpre_Fj_eq with ⟨t_b, _, hpos_b, htake_b⟩
  set z_big := sigmaIter k hk d (sigmaIter k hk (2 * k + 2) [.A])
  set z_small := sigmaIter k hk d [.A]
  have hsp_b : (expandWord k hk z_big).take t_b ++ expandWord k hk z_small ++
      (expandWord k hk z_big).drop (t_b + (expandWord k hk z_small).length) = expandWord k hk z_big := by
    calc _ = (expandWord k hk z_big).take t_b ++ ((expandWord k hk z_big).drop t_b).take _ ++ _ := by rw [htake_b]
      _ = (expandWord k hk z_big).take (t_b + _) ++ _ := by rw [List.take_add]
      _ = _ := List.take_append_drop _ _
  have hz_big_v : ValidZ k hk z_big := validZ_sigmaIter d (validZ_sigmaIter (2 * k + 2) (validZ_A k hk))
  have hz_small_v : ValidZ k hk z_small := validZ_sigmaIter d (validZ_A k hk)
  rcases expandWord_infix_parse hz_big_v hz_small_v hsp_b with ⟨t_s, _, hpos_s, htake_s⟩
  have hsp_s : z_big.take t_s ++ z_small ++ z_big.drop (t_s + z_small.length) = z_big := by
    calc _ = z_big.take t_s ++ (z_big.drop t_s).take _ ++ _ := by rw [htake_s]
      _ = z_big.take (t_s + _) ++ _ := by rw [List.take_add]
      _ = _ := List.take_append_drop _ _
  rcases sigmaIter_infix_parse d (validZ_sigmaIter (2 * k + 2) (validZ_A k hk)) (validZ_A k hk) hsp_s with
    ⟨idx, _, hpos_idx, htake_idx⟩
  simp only [List.length_singleton] at htake_idx
  set z2k2 := sigmaIter k hk (2 * k + 2) [.A]
  have hidx_lt : idx < z2k2.length := by
    by_contra hge
    have hle : z2k2.length ≤ idx := by omega
    have : (z2k2.drop idx).take 1 = [] := by rw [List.drop_eq_nil_of_le hle]; rfl
    rw [this] at htake_idx; simp at htake_idx
  have hidx_A : z2k2[idx]? = some .A := by
    rw [List.getElem?_eq_getElem hidx_lt]
    have h1 : (z2k2.drop idx).take 1 = [z2k2[idx]'hidx_lt] := by
      rw [List.drop_eq_getElem_cons hidx_lt]; rfl
    rw [h1] at htake_idx; exact congrArg some (List.cons.inj htake_idx).1
  have hc_start_pi : c_start = (piWord r (sigmaIter k hk d (z2k2.take idx))).length := by
    have hts_eq : t_s = (sigmaIter k hk d (z2k2.take idx)).length := by
      have hts_le : t_s ≤ z_big.length := by
        by_contra hgt
        rw [List.take_of_length_le (by omega)] at hsp_s
        have := congrArg List.length hsp_s
        have hpos := List.length_pos_iff_ne_nil.mpr hz_small_v.nonempty
        simp at this; omega
      rw [List.length_take_of_le hts_le] at hpos_idx; exact hpos_idx
    have htake_s_eq : z_big.take t_s = sigmaIter k hk d (z2k2.take idx) := by
      have hsp3 : z_big = sigmaIter k hk d (z2k2.take idx) ++ sigmaIter k hk d (z2k2.drop idx) := by
        rw [← sigmaIter_append, List.take_append_drop]
      rw [hsp3, hts_eq, List.take_left]
    rw [htake_s_eq] at hpos_s
    have htb_eq : t_b = (expandWord k hk (sigmaIter k hk d (z2k2.take idx))).length := by
      rw [List.length_take_of_le (by omega)] at hpos_s; exact hpos_s
    have htake_b_eq : (expandWord k hk z_big).take t_b = expandWord k hk (sigmaIter k hk d (z2k2.take idx)) := by
      have hsp3 : expandWord k hk z_big =
          expandWord k hk (sigmaIter k hk d (z2k2.take idx)) ++
          expandWord k hk (sigmaIter k hk d (z2k2.drop idx)) := by
        rw [← expandWord_append, ← sigmaIter_append, List.take_append_drop]
      rw [hsp3, htb_eq, List.take_left]
    rw [← hlen_preFj, hpos_b]; unfold blockPos; rw [htake_b_eq, piWord_eq_renderBlocks]
  have hidx_ne_mid : idx ≠ (sigmaIter k hk (2 * k + 1) [.A]).length + (sigmaIter k hk k [.A]).length := by
    intro hmid_eq
    have hdecomp_2k2 : z2k2 = sigmaIter k hk (2 * k + 1) [.A] ++
        (sigmaIter k hk k [.A]).map flipSym ++ [.A] ++
        (sigmaIter k hk k [.A]).map flipSym ++ sigmaIter k hk (2 * k + 1) [.A] := by
      have h1 := sigmaIter_A_decomp_2k1 k hk
      have h2 := sigmaIter_A_decomp_k_succ k hk
      calc z2k2 = sigmaList k hk (sigmaIter k hk (2 * k + 1) [.A]) := rfl
        _ = sigmaList k hk (sigmaIter k hk (2 * k) [.A] ++ (sigmaIter k hk k [.A]).map flipSym ++
              sigmaIter k hk (2 * k) [.A]) := by rw [h1]
        _ = sigmaIter k hk (2 * k + 1) [.A] ++ (sigmaIter k hk (k + 1) [.A]).map flipSym ++
              sigmaIter k hk (2 * k + 1) [.A] := by
            simp [sigmaList_append, sigmaList_map_flip, sigmaIter]
        _ = sigmaIter k hk (2 * k + 1) [.A] ++
              (sigmaIter k hk k [.A] ++ [Sym.B] ++ sigmaIter k hk k [.A]).map flipSym ++
              sigmaIter k hk (2 * k + 1) [.A] := by rw [h2]
        _ = _ := by simp [flipSym, List.append_assoc]
    have htake_mid : z2k2.take idx =
        sigmaIter k hk (2 * k + 1) [.A] ++ (sigmaIter k hk k [.A]).map flipSym := by
      rw [hdecomp_2k2]
      have hrew : sigmaIter k hk (2 * k + 1) [.A] ++ (sigmaIter k hk k [.A]).map flipSym ++ [.A] ++
          (sigmaIter k hk k [.A]).map flipSym ++ sigmaIter k hk (2 * k + 1) [.A] =
          (sigmaIter k hk (2 * k + 1) [.A] ++ (sigmaIter k hk k [.A]).map flipSym) ++
          ([.A] ++ (sigmaIter k hk k [.A]).map flipSym ++ sigmaIter k hk (2 * k + 1) [.A]) := by
        simp [List.append_assoc]
      rw [hrew, show idx = (sigmaIter k hk (2 * k + 1) [.A] ++ (sigmaIter k hk k [.A]).map flipSym).length by
        simp [hmid_eq], List.take_left]
    rw [htake_mid, sigmaIter_append, piWord_append, List.length_append,
        ← sigmaIter_add, sigmaIter_map_flip, piWord_map_flip, List.length_map,
        ← sigmaIter_add] at hc_start_pi
    have hlen1 : (piWord r (sigmaIter k hk (d + (2 * k + 1)) [.A])).length = Lval r n := by
      have := congrArg List.length (piWord_sigmaIter_A_F r (d + (2 * k + 1)))
      rw [show 2 * r + 1 + (d + (2 * k + 1)) = n by omega] at this
      unfold F at this; unfold Lval; simp at this; omega
    have hlen2 : (piWord r (sigmaIter k hk (d + k) [.A])).length = Lval r m' := by
      have := congrArg List.length (piWord_sigmaIter_A_F r (d + k))
      rw [show 2 * r + 1 + (d + k) = m' by omega] at this
      unfold F at this; unfold Lval; simp at this; omega
    rw [hlen1, hlen2] at hc_start_pi
    unfold F at hc_start_lt'; unfold Lval at hc_start_pi
    simp at hc_start_lt'; omega
  have hS2_eq : ([0, 0] ++ M r (2 * k + j))[d_min]? = (F r (j + 1))[d_min]? := by
    rcases M_prefix_le hr (show j + 1 ≤ 2 * k + j by omega) with ⟨rest, hrest⟩
    have hlen_j1 : d_min < ([0, 0] ++ M r (j + 1)).length := by
      have h1 := Lval_succ_ge_k (r := r) (n := j) hjk
      unfold Lval at h1 hd_lt; simp; omega
    rw [← hrest, ← List.append_assoc, List.getElem?_append_left hlen_j1]
    unfold F; rw [List.getElem?_append_left hlen_j1]
  have hS1_eq : ([0, 0] ++ M r j ++ [0, 0] ++ (M r m').map (tau r))[d_min]? = w_e[e - 1]? := by
    have hlen_j : ([0, 0] ++ M r j).length = Lval r j := by unfold Lval; simp
    rw [show [0, 0] ++ M r j ++ [0, 0] ++ (M r m').map (tau r) =
        ([0, 0] ++ M r j) ++ ([0, 0] ++ (M r m').map (tau r)) by simp [List.append_assoc],
        List.getElem?_append_right (by omega), hlen_j,
        show d_min - Lval r j = e - 1 by omega]
    simp [w_e, List.getElem?_take_of_lt (by omega : e - 1 < e)]
  rcases sigmaIter_A_2k2_every_A_except_mid k hk hidx_A hidx_ne_mid with
    ⟨hnext1, hnext2⟩ | ⟨hge2, hprev2, hprev1⟩
  · have htake3 : (z2k2.drop idx).take 3 = [.A, .beta ⟨0, hk⟩, .A] := by
      apply List.ext_getElem?; intro q
      rcases (show q = 0 ∨ q = 1 ∨ q = 2 ∨ 3 ≤ q by omega) with rfl | rfl | rfl | hq
      · simpa [List.getElem?_take_of_lt (show 0 < 3 by omega), List.getElem?_drop] using hidx_A
      · simpa [List.getElem?_take_of_lt (show 1 < 3 by omega), List.getElem?_drop] using hnext1
      · simpa [List.getElem?_take_of_lt (show 2 < 3 by omega), List.getElem?_drop] using hnext2
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
    have hsp_z : z2k2 = z2k2.take idx ++ [.A, .beta ⟨0, hk⟩, .A] ++ z2k2.drop (idx + 3) := by
      calc z2k2 = z2k2.take (idx + 3) ++ z2k2.drop (idx + 3) := (List.take_append_drop _ _).symm
        _ = z2k2.take idx ++ (z2k2.drop idx).take 3 ++ z2k2.drop (idx + 3) := by rw [List.take_add]
        _ = _ := by rw [htake3]
    have hFn1_get : (F r (n + 1))[c_start + d_min]? = (F r (j + 1))[d_min]? := by
      have h1 : F r (n + 1) = piWord r (sigmaIter k hk d (z2k2.take idx)) ++
          piWord r (sigmaIter k hk (d + 1) [.A]) ++
          (piWord r (sigmaIter k hk d (z2k2.drop (idx + 3))) ++ [0, 0]) := by
        have hA1 : sigmaIter k hk d [.A, .beta ⟨0, hk⟩, .A] = sigmaIter k hk (d + 1) [.A] := by
          have : ([.A, .beta ⟨0, hk⟩, .A] : List (Sym k)) = sigmaIter k hk 1 [.A] := by
            simp [sigmaIter, sigmaList, sigma]
          rw [this, ← sigmaIter_add]
        rw [hFn1_rb, ← piWord_eq_renderBlocks]
        conv_lhs => rw [show z_big = sigmaIter k hk d z2k2 from rfl, hsp_z]
        rw [sigmaIter_append, sigmaIter_append, hA1, piWord_append, piWord_append]
        simp [List.append_assoc]
      have hlt_pi : d_min < (piWord r (sigmaIter k hk (d + 1) [.A])).length := by
        have hlen := congrArg List.length (piWord_sigmaIter_A_F r (d + 1))
        rw [show 2 * r + 1 + (d + 1) = j + 1 by omega] at hlen
        change (piWord r (sigmaIter k hk (d + 1) [.A]) ++ [0, 0]).length = (F r (j + 1)).length at hlen
        have h2 := Lval_succ_ge_k (r := r) (n := j) hjk
        unfold F at hlen; unfold Lval at h2 hd_lt; simp at hlen; omega
      rw [h1, List.append_assoc, List.getElem?_append_right (by omega), ← hc_start_pi,
          Nat.add_sub_cancel_left, List.getElem?_append_left hlt_pi]
      have hFj1 := piWord_sigmaIter_A_F r (d + 1)
      rw [show 2 * r + 1 + (d + 1) = j + 1 by omega] at hFj1
      rw [← hFj1, List.getElem?_append_left hlt_pi]
    have hc_get : (F r (n + 1))[c_start + d_min]? = w_e[e - 1]? := by
      have hc_n1' : pre ++ c ++ suf = F r (n + 1) := hc_n1
      rw [← hc_n1', List.append_assoc, List.getElem?_append_right (by omega)]
      have hsub : c_start + d_min - pre.length = 2 * e + (M r j).length - 1 := by
        have hLv : Lval r j = (M r j).length + 2 := rfl
        dsimp only [c_start, e]; omega
      rw [List.getElem?_append_left (by rw [hc_len]; omega), hsub]
      dsimp only [c]
      rw [List.append_assoc, List.getElem?_append_right (by simp [hwe_len]; omega),
          List.length_reverse, hwe_len,
          show 2 * e + (M r j).length - 1 - e = (M r j).length + (e - 1) by omega,
          List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
    rw [hFn1_get, ← hS2_eq] at hc_get
    exact hd_ne (hS1_eq.trans hc_get.symm)
  · have htake3 : (z2k2.drop (idx - 2)).take 3 = [.A, .beta ⟨0, hk⟩, .A] := by
      apply List.ext_getElem?; intro q
      rcases (show q = 0 ∨ q = 1 ∨ q = 2 ∨ 3 ≤ q by omega) with rfl | rfl | rfl | hq
      · simpa [List.getElem?_take_of_lt (show 0 < 3 by omega), List.getElem?_drop] using hprev2
      · simpa [List.getElem?_take_of_lt (show 1 < 3 by omega), List.getElem?_drop, show idx - 2 + 1 = idx - 1 by omega] using hprev1
      · simpa [List.getElem?_take_of_lt (show 2 < 3 by omega), List.getElem?_drop, show idx - 2 + 2 = idx by omega] using hidx_A
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
    have hsp_z : z2k2 = z2k2.take (idx - 2) ++ [.A, .beta ⟨0, hk⟩, .A] ++ z2k2.drop (idx + 1) := by
      have hidx_eq : idx - 2 + 3 = idx + 1 := by omega
      calc z2k2 = z2k2.take (idx + 1) ++ z2k2.drop (idx + 1) := (List.take_append_drop _ _).symm
        _ = z2k2.take (idx - 2 + 3) ++ z2k2.drop (idx + 1) := by rw [hidx_eq]
        _ = z2k2.take (idx - 2) ++ (z2k2.drop (idx - 2)).take 3 ++ z2k2.drop (idx + 1) := by rw [List.take_add]
        _ = _ := by rw [htake3]
    set P_start := (piWord r (sigmaIter k hk d (z2k2.take (idx - 2)))).length
    have hP_start_eq : P_start + Lval r (j + 1) = c_start + Lval r j := by
      have htk : z2k2.take idx = z2k2.take (idx - 2) ++ [.A, .beta ⟨0, hk⟩] := by
        have h1 : (z2k2.drop (idx - 2)).take 2 = [.A, .beta ⟨0, hk⟩] := by
          have := congrArg (List.take 2) htake3
          simpa [List.take_take] using this
        calc z2k2.take idx = z2k2.take (idx - 2 + 2) := by congr 1; omega
          _ = z2k2.take (idx - 2) ++ (z2k2.drop (idx - 2)).take 2 := List.take_add
          _ = _ := by rw [h1]
      rw [htk, sigmaIter_append, piWord_append, List.length_append] at hc_start_pi
      have hlen_Ab : (piWord r (sigmaIter k hk d [.A, .beta ⟨0, hk⟩])).length + Lval r j = Lval r (j + 1) := by
        have hA1 : sigmaIter k hk d [.A, .beta ⟨0, hk⟩] ++ sigmaIter k hk d [.A] = sigmaIter k hk (d + 1) [.A] := by
          rw [← sigmaIter_append]
          have : ([.A, .beta ⟨0, hk⟩, .A] : List (Sym k)) = sigmaIter k hk 1 [.A] := by
            simp [sigmaIter, sigmaList, sigma]
          simpa [← sigmaIter_add] using congrArg (sigmaIter k hk d) this
        have h1 := congrArg (fun l => (piWord r l).length) hA1
        rw [piWord_append, List.length_append] at h1
        have hlen_j : (piWord r (sigmaIter k hk d [.A])).length = Lval r j := by
          have := congrArg List.length (piWord_sigmaIter_A_F r d)
          rw [show 2 * r + 1 + d = j by omega] at this; unfold F at this; unfold Lval; simp at this; omega
        have hlen_j1 : (piWord r (sigmaIter k hk (d + 1) [.A])).length = Lval r (j + 1) := by
          have := congrArg List.length (piWord_sigmaIter_A_F r (d + 1))
          rw [show 2 * r + 1 + (d + 1) = j + 1 by omega] at this; unfold F at this; unfold Lval; simp at this; omega
        omega
      omega
    have ha0_eq_P : pre.length = P_start + ((F r (j + 1)).length - 1 - d_min) := by
      have hlenF1 : (F r (j + 1)).length = Lval r (j + 1) + 2 := by unfold F Lval; simp
      have hLj1 : 2 * Lval r j ≤ Lval r (j + 1) := by
        have := Lval_succ_ge_k (r := r) (n := j) hjk; omega
      omega
    have hFn1_get : (F r (n + 1))[pre.length]? = (F r (j + 1))[d_min]? := by
      have h1' : F r (n + 1) = piWord r (sigmaIter k hk d (z2k2.take (idx - 2))) ++
          F r (j + 1) ++
          (piWord r (sigmaIter k hk d (z2k2.drop (idx + 1))) ++ [0, 0]).drop 2 := by
        have hA1 : sigmaIter k hk d [.A, .beta ⟨0, hk⟩, .A] = sigmaIter k hk (d + 1) [.A] := by
          have : ([.A, .beta ⟨0, hk⟩, .A] : List (Sym k)) = sigmaIter k hk 1 [.A] := by
            simp [sigmaIter, sigmaList, sigma]
          rw [this, ← sigmaIter_add]
        have hFj1 : F r (j + 1) = piWord r (sigmaIter k hk (d + 1) [.A]) ++ [0, 0] := by
          rw [piWord_sigmaIter_A_F r (d + 1), show 2 * r + 1 + (d + 1) = j + 1 by omega]
        have hrest00 : [0, 0] ++ (piWord r (sigmaIter k hk d (z2k2.drop (idx + 1))) ++ [0, 0]).drop 2 =
            piWord r (sigmaIter k hk d (z2k2.drop (idx + 1))) ++ [0, 0] := by
          cases hrem : sigmaIter k hk d (z2k2.drop (idx + 1)) with
          | nil => rfl
          | cons x xs =>
            simp only [piWord, List.flatMap_cons, List.append_assoc]
            cases x <;> simp [piBlock]
        rw [hFn1_rb, ← piWord_eq_renderBlocks]
        conv_lhs => rw [show z_big = sigmaIter k hk d z2k2 from rfl, hsp_z]
        simp only [sigmaIter_append, piWord_append, hA1, hFj1, List.append_assoc]
        rw [hrest00]
      have hlt_F1 : d_min < (F r (j + 1)).length := by
        have := Lval_succ_ge_k (r := r) (n := j) hjk
        unfold F Lval at *; simp; omega
      rw [h1', ha0_eq_P, List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left, List.getElem?_append_left (by omega)]
      exact (pal_getElem?_symm (F_isPal hr (j + 1)) hlt_F1).symm
    have hc_get : (F r (n + 1))[pre.length]? = w_e[e - 1]? := by
      have hc_n1' : pre ++ c ++ suf = F r (n + 1) := hc_n1
      rw [← hc_n1', List.append_assoc, List.getElem?_append_right (le_refl _), Nat.sub_self,
          List.getElem?_append_left (by rw [hc_len]; omega)]
      dsimp only [c]
      rw [List.append_assoc, List.getElem?_append_left (by simp [hwe_len]; omega),
          List.getElem?_eq_getElem (by simp [hwe_len]; omega), List.getElem_reverse,
          List.getElem?_eq_getElem (by omega)]
      simp [hwe_len]
    rw [hFn1_get, ← hS2_eq] at hc_get
    exact hd_ne (hS1_eq.trans hc_get.symm)

/-- Case E of `F_isRich` (`n ≥ 2k + 1`). -/
lemma F_isRich_step_E {r n : ℕ} (hr : 2 ≤ r) (hn : 2 * (2 * r + 1) + 1 ≤ n) (ih : IsRich (F r n)) :
    IsRich (F r n ++ (M r (n - (2 * r + 1))).map (tau r)) ∧
      ¬ ((M r (n - (2 * r + 1))).map (tau r) <:+: (F r n ++ (M r (n - (2 * r + 1))).map (tau r)).dropLast) := by
  set k := 2 * r + 1
  have hk : 1 ≤ k := by omega
  let mid := (M r (n - k)).map (tau r)
  set j := n - 2 * k - 1
  set m' := n - k - 1
  have hj_eq : n = 2 * k + 1 + j := by omega
  have hm'_eq : m' = k + j := by omega
  have hF_succ : F r (n + 1) = F r n ++ mid ++ (F r n).reverse := by
    rw [F_isPal hr n]; unfold F mid; rw [M_succ_ge_k (by omega)]; simp [k, List.append_assoc]
  have hmid_decomp : mid = (M r m').map (tau r) ++ [0, 0] ++ M r j ++ [0, 0] ++ (M r m').map (tau r) := by
    have h1 := M_succ_ge_k (r := r) (n := m') (by omega)
    rw [show m' + 1 = n - k by omega, show m' - (2 * r + 1) = j by omega] at h1
    show (M r (n - k)).map (tau r) = _
    rw [h1]
    simp [List.map_append, List.map_map, Function.comp_def, tau_zero, tau_invol, List.append_assoc]
  have hex_mis := wing_mismatch_exists hr j (n - 1) m' (by omega) (by omega)
  classical
  let d_min := Nat.find hex_mis
  have hd_spec := Nat.find_spec hex_mis
  have hd_lt : d_min < 2 * Lval r j := hd_spec.1
  have hd_ne : ([0, 0] ++ M r j ++ [0, 0] ++ (M r m').map (tau r))[d_min]? ≠
      ([0, 0] ++ M r (n - 1))[d_min]? := hd_spec.2
  have hd_min_prop : ∀ d < d_min,
      ([0, 0] ++ M r j ++ [0, 0] ++ (M r m').map (tau r))[d]? = ([0, 0] ++ M r (n - 1))[d]? := by
    intro d hd; by_contra hneq; exact Nat.find_min hex_mis hd ⟨lt_trans hd hd_lt, hneq⟩
  have hd_ge : Lval r j ≤ d_min := by
    by_contra hlt
    apply hd_ne
    rcases M_prefix_le hr (show j ≤ n - 1 by omega) with ⟨rest, hrest⟩
    have hlen_j : ([0, 0] ++ M r j).length = Lval r j := by unfold Lval; simp
    have hlt_j : d_min < ([0, 0] ++ M r j).length := by omega
    rw [show [0, 0] ++ M r j ++ [0, 0] ++ (M r m').map (tau r) =
          ([0, 0] ++ M r j) ++ ([0, 0] ++ (M r m').map (tau r)) by simp [List.append_assoc],
        List.getElem?_append_left hlt_j,
        ← hrest, show [0, 0] ++ (M r j ++ rest) = ([0, 0] ++ M r j) ++ rest by simp [List.append_assoc],
        List.getElem?_append_left hlt_j]
  set e := d_min - Lval r j + 1
  have he1 : 1 ≤ e := by omega
  have hele : e ≤ Lval r j := by omega
  have he_lt_m : e ≤ (M r m').length + 2 := by
    have := Lval_shift_k_ge_16 hr j
    rw [show j + (2 * r + 1) = m' by omega] at this
    unfold Lval at this hd_lt hd_ge; omega
  set lcp := (M r m').length + d_min
  have hlcp_lt : lcp < mid.length := by
    rw [hmid_decomp]; simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]
    have h1 := Lval_shift_k_ge_16 hr j
    rw [show j + (2 * r + 1) = m' by omega] at h1
    unfold Lval at h1 hd_lt hd_ge; omega
  have hagree_lcp : mid.take lcp = ((M r m').map (tau r) ++ [0, 0] ++ M r (n - 1) ++ [0, 0]).take lcp := by
    apply List.ext_getElem?; intro idx
    by_cases hidx : idx < lcp
    · rw [List.getElem?_take_of_lt hidx, List.getElem?_take_of_lt hidx]
      by_cases h1 : idx < (M r m').length
      · rw [hmid_decomp]
        rw [show (M r m').map (tau r) ++ [0, 0] ++ M r j ++ [0, 0] ++ (M r m').map (tau r) =
              (M r m').map (tau r) ++ ([0, 0] ++ M r j ++ [0, 0] ++ (M r m').map (tau r)) by simp [List.append_assoc],
            show (M r m').map (tau r) ++ [0, 0] ++ M r (n - 1) ++ [0, 0] =
              (M r m').map (tau r) ++ ([0, 0] ++ M r (n - 1) ++ [0, 0]) by simp [List.append_assoc],
            List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega)]
      · have hL_side : mid[idx]? = ([0, 0] ++ M r j ++ [0, 0] ++ (M r m').map (tau r))[idx - (M r m').length]? := by
          rw [hmid_decomp,
              show (M r m').map (tau r) ++ [0, 0] ++ M r j ++ [0, 0] ++ (M r m').map (tau r) =
                (M r m').map (tau r) ++ ([0, 0] ++ M r j ++ [0, 0] ++ (M r m').map (tau r)) by simp [List.append_assoc],
              List.getElem?_append_right (by simp; omega), List.length_map]
        have hR_side : ((M r m').map (tau r) ++ [0, 0] ++ M r (n - 1) ++ [0, 0])[idx]? =
            ([0, 0] ++ M r (n - 1))[idx - (M r m').length]? := by
          have hlt_n1 : idx - (M r m').length < ([0, 0] ++ M r (n - 1)).length := by
            have h2 := Lval_shift_k_ge_16 hr j
            have h3 := Lval_shift_k_ge_16 hr m'
            rw [show j + (2 * r + 1) = m' by omega] at h2
            rw [show m' + (2 * r + 1) = n - 1 by omega] at h3
            simp; unfold Lval at h2 h3 hd_lt; omega
          rw [show (M r m').map (tau r) ++ [0, 0] ++ M r (n - 1) ++ [0, 0] =
                (M r m').map (tau r) ++ (([0, 0] ++ M r (n - 1)) ++ [0, 0]) by simp [List.append_assoc],
              List.getElem?_append_right (by simp; omega), List.length_map,
              List.getElem?_append_left hlt_n1]
        rw [hL_side, hR_side]
        exact hd_min_prop (idx - (M r m').length) (by omega)
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  let w_e := ([0, 0] ++ (M r m').map (tau r)).take e
  have hwe_len : w_e.length = e := List.length_take_of_le (by simp; omega)
  let c := w_e.reverse ++ M r j ++ w_e
  have hc_len : c.length = 2 * e + (M r j).length := by simp [c, hwe_len]; omega
  have hcenter : ∀ t, lcp < t → t ≤ mid.length →
      let s_len := t - ((M r m').length + 2 + (M r j).length)
      let w := ([0, 0] ++ (M r m').map (tau r)).take s_len
      let u := w.reverse ++ M r j ++ w
      u ≠ [] ∧ IsPal u ∧ u <:+ F r n ++ mid.take t ∧ ¬ (u <:+: (F r n ++ mid.take t).dropLast) := by
    intro t ht_gt htle
    dsimp only
    set s_len := t - ((M r m').length + 2 + (M r j).length)
    have hs_ge_e : e ≤ s_len := by
      have hLv : Lval r j = (M r j).length + 2 := rfl
      dsimp only [s_len, e, lcp] at ht_gt ⊢; omega
    have hs_le : s_len ≤ (M r m').length + 2 := by
      rw [hmid_decomp] at htle; simp at htle; omega
    let w := ([0, 0] ++ (M r m').map (tau r)).take s_len
    have hw_len : w.length = s_len := List.length_take_of_le (by simp; omega)
    let u := w.reverse ++ M r j ++ w
    have hM_m_pal : IsPal ((M r m').map (tau r)) := by
      unfold IsPal; rw [← List.map_reverse, M_isPal hr m']
    change u ≠ [] ∧ IsPal u ∧ u <:+ F r n ++ mid.take t ∧ ¬ (u <:+: (F r n ++ mid.take t).dropLast)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hnil
      have hlen := congrArg List.length hnil
      have hpos := M_length_pos hr j
      simp only [u, List.length_append, List.length_reverse, List.length_nil] at hlen; omega
    · have hpal := isPal_append_reverse w.reverse (M r j) (M_isPal hr j)
      simpa [u, List.append_assoc, List.reverse_reverse] using hpal
    · have htake_mid : mid.take t = (M r m').map (tau r) ++ [0, 0] ++ M r j ++ w := by
        rw [hmid_decomp]
        have hrew : (M r m').map (tau r) ++ [0, 0] ++ M r j ++ [0, 0] ++ (M r m').map (tau r) =
            ((M r m').map (tau r) ++ [0, 0] ++ M r j) ++ ([0, 0] ++ (M r m').map (tau r)) := by
          simp [List.append_assoc]
        rw [hrew, List.take_append, List.take_of_length_le (by simp; dsimp only [lcp] at ht_gt; unfold Lval at hd_ge; omega)]
        have hsub : t - ((M r m').map (tau r) ++ [0, 0] ++ M r j).length = s_len := by
          dsimp only [s_len]; congr 1; simp; omega
        rw [hsub]
      rw [htake_mid]
      refine ⟨F r n ++ ((M r m').map (tau r) ++ [0, 0]).take (((M r m').length + 2) - s_len), ?_⟩
      have hrev_w : w.reverse = ((M r m').map (tau r) ++ [0, 0]).drop (((M r m').length + 2) - s_len) := by
        have hrev_eq : ((M r m').map (tau r) ++ [0, 0]).reverse = [0, 0] ++ (M r m').map (tau r) := by
          rw [List.reverse_append, hM_m_pal]; rfl
        have h1 : w.reverse = (((M r m').map (tau r) ++ [0, 0]).reverse.take s_len).reverse := by
          simp [w, hrev_eq]
        rw [h1, List.reverse_take, List.reverse_reverse, List.length_reverse]
        simp [List.length_append]
      dsimp only [u]
      rw [hrev_w]
      simp only [← List.append_assoc]
      rw [List.append_assoc (F r n), List.take_append_drop]
      simp [List.append_assoc]
    · rintro ⟨a, b, hab⟩
      have hne_t : mid.take t ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
      rw [List.dropLast_append_of_ne_nil hne_t] at hab
      have hpref_n1 : (F r n ++ (mid.take t).dropLast) <+: F r (n + 1) := by
        rw [hF_succ]
        have h1 : (mid.take t).dropLast <+: mid :=
          (List.dropLast_prefix _).trans (List.take_prefix _ _)
        rcases h1 with ⟨rest, hrest⟩
        exact ⟨rest ++ (F r n).reverse, by rw [← List.append_assoc, List.append_assoc (F r n), hrest]⟩
      have hw_pref : w_e <+: w := by
        refine ⟨w.drop e, ?_⟩
        have : w.take e = w_e := by simp [w, w_e, List.take_take, min_eq_left hs_ge_e]
        conv_lhs => arg 1; rw [← this]
        exact List.take_append_drop _ _
      rcases hw_pref with ⟨w_rest, hw_rest⟩
      have hlen_wrest : w_rest.length = s_len - e := by
        have := congrArg List.length hw_rest; simp [hwe_len, hw_len] at this; omega
      have hu_c : u = w_rest.reverse ++ c ++ w_rest := by
        simp only [u, c, ← hw_rest, List.reverse_append, List.append_assoc]
      set a0 := a.length + (s_len - e)
      set split_pos := (F r n).length + (M r m').length + 2
      have ha_bound : a.length + s_len ≤ split_pos - 1 := by
        have hlen := congrArg List.length hab
        have hlen_u : u.length = 2 * s_len + (M r j).length := by simp [u, hw_len]; omega
        rw [List.length_append, List.length_append, hlen_u, List.length_append, List.length_dropLast,
            List.length_take_of_le htle] at hlen
        omega
      have hc_eq : (a ++ w_rest.reverse) ++ c ++ (w_rest ++ b) = F r n ++ (mid.take t).dropLast := by
        rw [← hab, hu_c]; simp [List.append_assoc]
      have ha0_len : (a ++ w_rest.reverse).length = a0 := by simp [a0, hlen_wrest]
      have htake_mid_eq : mid.take t = (M r m').map (tau r) ++ [0, 0] ++ M r j ++ w := by
        rw [hmid_decomp]
        have hrew : (M r m').map (tau r) ++ [0, 0] ++ M r j ++ [0, 0] ++ (M r m').map (tau r) =
            ((M r m').map (tau r) ++ [0, 0] ++ M r j) ++ ([0, 0] ++ (M r m').map (tau r)) := by
          simp [List.append_assoc]
        rw [hrew, List.take_append, List.take_of_length_le (by simp; dsimp only [lcp] at ht_gt; unfold Lval at hd_ge; omega)]
        have hsub : t - ((M r m').map (tau r) ++ [0, 0] ++ M r j).length = s_len := by simp [s_len]; omega
        rw [hsub]
      have hw_ne : w ≠ [] := List.ne_nil_of_length_pos (by simp [hw_len]; omega)
      have hc_in_split_imp_Fn : a0 + c.length ≤ split_pos → c <:+: F r n := by
        intro hle_sp
        have htake_sp : (F r n ++ (mid.take t).dropLast).take split_pos =
            F r n ++ (M r m').map (tau r) ++ [0, 0] := by
          rw [htake_mid_eq, List.dropLast_append_of_ne_nil hw_ne]
          have hrew : F r n ++ ((M r m').map (tau r) ++ [0, 0] ++ M r j ++ w.dropLast) =
              (F r n ++ (M r m').map (tau r) ++ [0, 0]) ++ (M r j ++ w.dropLast) := by
            simp [List.append_assoc]
          rw [hrew, show split_pos = (F r n ++ (M r m').map (tau r) ++ [0, 0]).length by
            simp [split_pos, List.length_append]; omega, List.take_left]
        by_cases hle_Fn : a0 + c.length ≤ (F r n).length
        · have h1 := congrArg (List.take (F r n).length) hc_eq
          rw [List.take_left] at h1
          have h2 : ((a ++ w_rest.reverse) ++ c ++ (w_rest ++ b)).take (F r n).length =
              (a ++ w_rest.reverse) ++ c ++ (w_rest ++ b).take ((F r n).length - (a0 + c.length)) := by
            rw [List.take_append, List.take_of_length_le (by simp [ha0_len]; omega),
                List.length_append, ha0_len]
          rw [h2] at h1
          exact ⟨a ++ w_rest.reverse, (w_rest ++ b).take ((F r n).length - (a0 + c.length)), h1⟩
        · have hc_lt_Fn1 : c.length < (F r (n - 1)).length := by
            have h1 := Lval_shift_k_ge_16 hr j
            have h2 := Lval_shift_k_ge_16 hr m'
            rw [show j + (2 * r + 1) = m' by omega] at h1
            rw [show m' + (2 * r + 1) = n - 1 by omega] at h2
            unfold F Lval at *; simp at *; omega
          have hFn_decomp : F r n = F r (n - 1) ++ (M r m').map (tau r) ++ F r (n - 1) := by
            have h1 := M_succ_ge_k (r := r) (n := n - 1) (by omega)
            rw [show n - 1 + 1 = n by omega, show n - 1 - (2 * r + 1) = m' by omega] at h1
            unfold F; rw [h1]; simp [List.append_assoc]
          have hdrop_pre : (F r n ++ (M r m').map (tau r) ++ [0, 0]).drop ((F r n).length - (F r (n - 1)).length) =
              F r (n - 1) ++ (M r m').map (tau r) ++ [0, 0] := by
            have hrew : F r n ++ (M r m').map (tau r) ++ [0, 0] =
                (F r (n - 1) ++ (M r m').map (tau r)) ++ (F r (n - 1) ++ (M r m').map (tau r) ++ [0, 0]) := by
              conv_lhs => rw [hFn_decomp]
              simp [List.append_assoc]
            have hlen_pre : (F r (n - 1) ++ (M r m').map (tau r)).length =
                (F r n).length - (F r (n - 1)).length := by
              conv_rhs => rw [hFn_decomp]
              simp [List.length_append]; omega
            rw [hrew, ← hlen_pre, List.drop_left]
          have hc_in_pre : c <:+: F r (n - 1) ++ (M r m').map (tau r) ++ [0, 0] := by
            refine ⟨(a ++ w_rest.reverse).drop ((F r n).length - (F r (n - 1)).length),
                (w_rest ++ b).take (split_pos - (a0 + c.length)), ?_⟩
            have h1 := congrArg (fun l => (l.take split_pos).drop ((F r n).length - (F r (n - 1)).length)) hc_eq
            rw [htake_sp, hdrop_pre] at h1
            have h2 : (((a ++ w_rest.reverse) ++ c ++ (w_rest ++ b)).take split_pos).drop
                ((F r n).length - (F r (n - 1)).length) =
                (a ++ w_rest.reverse).drop ((F r n).length - (F r (n - 1)).length) ++ c ++
                  (w_rest ++ b).take (split_pos - (a0 + c.length)) := by
              rw [List.take_append, List.take_of_length_le (by simp [ha0_len]; omega),
                  List.length_append, ha0_len,
                  List.append_assoc, List.drop_append_of_le_length (by omega)]
              simp [List.append_assoc]
            rw [h2] at h1; exact h1
          have hpre_Fn : F r (n - 1) ++ (M r m').map (tau r) ++ [0, 0] <+: F r n := by
            rw [hFn_decomp]; refine ⟨M r (n - 1) ++ [0, 0], ?_⟩; unfold F; simp [List.append_assoc]
          exact hc_in_pre.trans hpre_Fn.isInfix
      by_cases hj1 : j < 2 * r - 1
      · have hd_eq : d_min = Lval r j := by
          by_contra hne
          have h := hd_min_prop (Lval r j) (by omega)
          have hlen_j : ([0, 0] ++ M r j).length = Lval r j := by unfold Lval; simp
          have hl : ([0, 0] ++ M r j ++ [0, 0] ++ (M r m').map (tau r))[Lval r j]? = some 0 := by
            rw [show [0, 0] ++ M r j ++ [0, 0] ++ (M r m').map (tau r) =
                  ([0, 0] ++ M r j) ++ ([0, 0] ++ (M r m').map (tau r)) by simp [List.append_assoc],
                List.getElem?_append_right (by omega), hlen_j, Nat.sub_self]; rfl
          rcases M_prefix_le hr (show j + 1 ≤ n - 1 by omega) with ⟨rest, hrest⟩
          have hlt_M : (M r j).length < (M r (j + 1)).length := by
            rw [M_lt_k (by omega), M_lt_k (by omega)]; exact Pext_length_lt_succ hr (by omega)
          have hmem : (M r (j + 1))[(M r j).length]'hlt_M ∈ P r (j + 1) := by
            have hmeq : M r (j + 1) = P r (j + 1) := by rw [M_lt_k (by omega), Pext_lt (by omega)]
            exact hmeq ▸ List.getElem_mem hlt_M
          have hne0 : (M r (j + 1))[(M r j).length]'hlt_M ≠ 0 := by
            have := P_mem_bounds hr (by omega) hmem; omega
          have hr' : ([0, 0] ++ M r (n - 1))[Lval r j]? = some ((M r (j + 1))[(M r j).length]'hlt_M) := by
            rw [← hrest, List.getElem?_append_right (by simp [Lval]),
                show Lval r j - ([0, 0] : List ℕ).length = (M r j).length by unfold Lval; simp,
                List.getElem?_append_left hlt_M, List.getElem?_eq_getElem hlt_M]
          rw [hl, hr'] at h; exact hne0 (Option.some.inj h).symm
        have he_eq : e = 1 := by omega
        have hwe_eq : w_e = [0] := by simp [w_e, he_eq]
        have hc_eq' : c = [0] ++ P r j ++ [0] := by
          simp only [c, hwe_eq, List.reverse_cons, List.reverse_nil, List.nil_append,
              M_lt_k (show j < 2 * r + 1 by omega), Pext_lt (show j < 2 * r by omega)]
        have hP_no0 : 0 ∉ P r j := fun h => by have := P_mem_bounds hr (by omega) h; omega
        have hc_le_sp : a0 + c.length ≤ split_pos := by
          by_contra hgt
          have h0_sp1 : (F r n ++ (mid.take t).dropLast)[split_pos - 1]? = some 0 := by
            rw [htake_mid_eq, List.dropLast_append_of_ne_nil hw_ne, List.getElem?_append_right (by omega)]
            simp only [List.append_assoc]
            rw [List.getElem?_append_right (by simp [split_pos]; omega),
                show split_pos - 1 - (F r n).length - ((M r m').map (tau r)).length = 1 by simp [split_pos]; omega]
            rfl
          rw [← hc_eq, List.append_assoc, List.getElem?_append_right (by rw [ha0_len]; omega),
              ha0_len, List.getElem?_append_left (by omega)] at h0_sp1
          rw [hc_eq'] at h0_sp1
          have hlen_c' : c.length = (P r j).length + 2 := by rw [hc_eq']; simp
          rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp; omega)] at h0_sp1
          exact hP_no0 (List.mem_of_getElem? h0_sp1)
        exact F_no_0P0 hr hj1 (by rw [← hj_eq, ← hc_eq']; exact hc_in_split_imp_Fn hc_le_sp)
      · by_cases hj2 : j = 2 * r - 1
        · have hMj_eq : M r j = R r := by rw [hj2, M_lt_k (by omega), Pext_lt (by omega), P_last hr]
          have hd_eq : d_min = Lval r j + 1 := by
            have hle_d : d_min ≤ Lval r j + 1 := by
              apply Nat.find_min'
              refine ⟨by unfold Lval; have := M_length_pos hr j; omega, ?_⟩
              have hlen_j : ([0, 0] ++ M r j).length = Lval r j := by unfold Lval; simp
              have hl : ([0, 0] ++ M r j ++ [0, 0] ++ (M r m').map (tau r))[Lval r j + 1]? = some 0 := by
                rw [show [0, 0] ++ M r j ++ [0, 0] ++ (M r m').map (tau r) =
                      ([0, 0] ++ M r j) ++ ([0, 0] ++ (M r m').map (tau r)) by simp [List.append_assoc],
                    List.getElem?_append_right (by omega), hlen_j,
                    show Lval r j + 1 - Lval r j = 1 by omega]; rfl
              rcases M_prefix_le hr (show j + 1 ≤ n - 1 by omega) with ⟨rest, hrest⟩
              have hM_j1 : M r (j + 1) = R r ++ [0] ++ R r := by
                rw [show j + 1 = 2 * r by omega, M_lt_k (by omega), Pext_top]; rfl
              have hr' : ([0, 0] ++ M r (n - 1))[Lval r j + 1]? = some 1 := by
                rw [← hrest, List.getElem?_append_right (by simp [Lval]),
                    show Lval r j + 1 - ([0, 0] : List ℕ).length = (R r).length + 1 by unfold Lval; rw [hMj_eq]; simp,
                    List.getElem?_append_left (by rw [hM_j1]; simp; have := R_length_ge_sixteen hr; omega),
                    hM_j1, List.getElem?_append_right (by simp)]
                have hsub : (R r).length + 1 - (R r ++ [0]).length = 0 := by simp
                rw [hsub, List.getElem?_eq_getElem (by have := R_length_ge_sixteen hr; omega), R_getElem_zero hr]
              rw [hl, hr']; simp
            have hge_d : Lval r j + 1 ≤ d_min := by
              by_contra hlt
              have heq : d_min = Lval r j := by omega
              apply hd_ne; rw [heq]
              have hlen_j : ([0, 0] ++ M r j).length = Lval r j := by unfold Lval; simp
              have hl : ([0, 0] ++ M r j ++ [0, 0] ++ (M r m').map (tau r))[Lval r j]? = some 0 := by
                rw [show [0, 0] ++ M r j ++ [0, 0] ++ (M r m').map (tau r) =
                      ([0, 0] ++ M r j) ++ ([0, 0] ++ (M r m').map (tau r)) by simp [List.append_assoc],
                    List.getElem?_append_right (by omega), hlen_j, Nat.sub_self]; rfl
              rcases M_prefix_le hr (show j + 1 ≤ n - 1 by omega) with ⟨rest, hrest⟩
              have hM_j1 : M r (j + 1) = R r ++ [0] ++ R r := by
                rw [show j + 1 = 2 * r by omega, M_lt_k (by omega), Pext_top]; rfl
              have hr' : ([0, 0] ++ M r (n - 1))[Lval r j]? = some 0 := by
                rw [← hrest, List.getElem?_append_right (by simp [Lval]),
                    show Lval r j - ([0, 0] : List ℕ).length = (R r).length by unfold Lval; rw [hMj_eq]; simp,
                    List.getElem?_append_left (by rw [hM_j1]; simp),
                    hM_j1, List.getElem?_append_left (by simp), List.getElem?_append_right (le_refl _), Nat.sub_self]
                rfl
              rw [hl, hr']
            omega
          have he_eq : e = 2 := by omega
          have hwe_eq : w_e = [0, 0] := by simp [w_e, he_eq]
          have hc_eq' : c = [0, 0] ++ R r ++ [0, 0] := by simp [c, hwe_eq, hMj_eq]
          have hR_no0 : 0 ∉ R r := fun h => by have := R_mem_bounds hr h; omega
          have hc_le_sp : a0 + c.length ≤ split_pos := by
            by_contra hgt
            have hlen_c' : c.length = 4 + (R r).length := by rw [hc_eq']; simp; omega
            rcases (show split_pos = a0 + 3 + (R r).length ∨
                (a0 + 2 ≤ split_pos - 1 ∧ split_pos - 1 < a0 + 2 + (R r).length) by omega) with heq_sp | ⟨h1, h2⟩
            · have h1_at : (F r n ++ (mid.take t).dropLast)[split_pos]? = some 1 := by
                rw [htake_mid_eq, List.dropLast_append_of_ne_nil hw_ne, List.getElem?_append_right (by omega)]
                simp only [List.append_assoc]
                rw [List.getElem?_append_right (by simp [split_pos]; omega),
                    show split_pos - (F r n).length - ((M r m').map (tau r)).length = 2 by simp [split_pos]; omega]
                simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ]
                rw [List.getElem?_append_left (M_length_pos hr j),
                    List.getElem?_eq_getElem (M_length_pos hr j), M_getElem_zero hr j]
              rw [← hc_eq, List.append_assoc, List.getElem?_append_right (by rw [ha0_len]; omega),
                  ha0_len, List.getElem?_append_left (by omega)] at h1_at
              rw [hc_eq', show split_pos - a0 = 3 + (R r).length by omega,
                  List.getElem?_append_right (by simp; omega)] at h1_at
              have hsub2 : 3 + (R r).length - ([0, 0] ++ R r).length = 1 := by simp; omega
              rw [hsub2] at h1_at; simp at h1_at
            · have h0_at : (F r n ++ (mid.take t).dropLast)[split_pos - 1]? = some 0 := by
                rw [htake_mid_eq, List.dropLast_append_of_ne_nil hw_ne, List.getElem?_append_right (by omega)]
                simp only [List.append_assoc]
                rw [List.getElem?_append_right (by simp [split_pos]; omega),
                    show split_pos - 1 - (F r n).length - ((M r m').map (tau r)).length = 1 by simp [split_pos]; omega]
                rfl
              rw [← hc_eq, List.append_assoc, List.getElem?_append_right (by rw [ha0_len]; omega),
                  ha0_len, List.getElem?_append_left (by omega)] at h0_at
              rw [hc_eq', List.getElem?_append_left (by simp; omega),
                  List.getElem?_append_right (by simp; omega)] at h0_at
              exact hR_no0 (List.mem_of_getElem? h0_at)
          exact F_no_00R00 hr (by rw [← hj2, ← hj_eq, ← hc_eq']; exact hc_in_split_imp_Fn hc_le_sp)
        · by_cases hj3 : j = 2 * r
          · have hMj_eq : M r j = Ptop r := by rw [hj3, M_lt_k (by omega), Pext_top]
            have hPtop_len_pos : 0 < (Ptop r).length := by
              have := Pext_length_pos (j := 2 * r) hr; rwa [Pext_top] at this
            have hPtop_first : (Ptop r)[0]'hPtop_len_pos = 1 := by
              have := Pext_getElem_zero (j := 2 * r) hr; simpa [Pext_top] using this
            have hd_eq : d_min = Lval r j + 2 := by
              have hle_d : d_min ≤ Lval r j + 2 := by
                apply Nat.find_min'
                refine ⟨by unfold Lval; have := M_length_pos hr j; omega, ?_⟩
                have hlen_j : ([0, 0] ++ M r j ++ [0, 0]).length = Lval r j + 2 := by unfold Lval; simp
                have hl : ([0, 0] ++ M r j ++ [0, 0] ++ (M r m').map (tau r))[Lval r j + 2]? = some (r + 1) := by
                  rw [List.getElem?_append_right (by omega), hlen_j, Nat.sub_self,
                      List.getElem?_map, List.getElem?_eq_getElem (M_length_pos hr m'), M_getElem_zero hr m']
                  simp [tau]; split_ifs <;> omega
                rcases M_prefix_le hr (show j + 1 ≤ n - 1 by omega) with ⟨rest, hrest⟩
                have hM_j1 : M r (j + 1) = Ptop r ++ [0, 0] ++ Ptop r := by
                  rw [show j + 1 = 2 * r + 1 by omega, M_eq_k]; rfl
                have hr' : ([0, 0] ++ M r (n - 1))[Lval r j + 2]? = some 1 := by
                  rw [← hrest, List.getElem?_append_right (by simp [Lval]),
                      show Lval r j + 2 - ([0, 0] : List ℕ).length = (Ptop r).length + 2 by unfold Lval; rw [hMj_eq]; simp,
                      List.getElem?_append_left (by rw [hM_j1]; simp; omega),
                      hM_j1, List.getElem?_append_right (by simp)]
                  have hsub : (Ptop r).length + 2 - (Ptop r ++ [0, 0]).length = 0 := by simp
                  rw [hsub, List.getElem?_eq_getElem hPtop_len_pos, hPtop_first]
                rw [hl, hr']; intro h; have := Option.some.inj h; omega
              have hge_d : Lval r j + 2 ≤ d_min := by
                by_contra hlt
                rcases (show d_min = Lval r j ∨ d_min = Lval r j + 1 by omega) with heq | heq
                · apply hd_ne; rw [heq]
                  have hlen_j : ([0, 0] ++ M r j).length = Lval r j := by unfold Lval; simp
                  have hl : ([0, 0] ++ M r j ++ [0, 0] ++ (M r m').map (tau r))[Lval r j]? = some 0 := by
                    rw [show [0, 0] ++ M r j ++ [0, 0] ++ (M r m').map (tau r) =
                          ([0, 0] ++ M r j) ++ ([0, 0] ++ (M r m').map (tau r)) by simp [List.append_assoc],
                        List.getElem?_append_right (by omega), hlen_j, Nat.sub_self]; rfl
                  rcases M_prefix_le hr (show j + 1 ≤ n - 1 by omega) with ⟨rest, hrest⟩
                  have hM_j1 : M r (j + 1) = Ptop r ++ [0, 0] ++ Ptop r := by
                    rw [show j + 1 = 2 * r + 1 by omega, M_eq_k]; rfl
                  have hr' : ([0, 0] ++ M r (n - 1))[Lval r j]? = some 0 := by
                    rw [← hrest, List.getElem?_append_right (by simp [Lval]),
                        show Lval r j - ([0, 0] : List ℕ).length = (Ptop r).length by unfold Lval; rw [hMj_eq]; simp,
                        List.getElem?_append_left (by rw [hM_j1]; simp),
                        hM_j1, List.getElem?_append_left (by simp), List.getElem?_append_right (le_refl _), Nat.sub_self]
                    rfl
                  rw [hl, hr']
                · apply hd_ne; rw [heq]
                  have hlen_j : ([0, 0] ++ M r j).length = Lval r j := by unfold Lval; simp
                  have hl : ([0, 0] ++ M r j ++ [0, 0] ++ (M r m').map (tau r))[Lval r j + 1]? = some 0 := by
                    rw [show [0, 0] ++ M r j ++ [0, 0] ++ (M r m').map (tau r) =
                          ([0, 0] ++ M r j) ++ ([0, 0] ++ (M r m').map (tau r)) by simp [List.append_assoc],
                        List.getElem?_append_right (by omega), hlen_j,
                        show Lval r j + 1 - Lval r j = 1 by omega]; rfl
                  rcases M_prefix_le hr (show j + 1 ≤ n - 1 by omega) with ⟨rest, hrest⟩
                  have hM_j1 : M r (j + 1) = Ptop r ++ [0, 0] ++ Ptop r := by
                    rw [show j + 1 = 2 * r + 1 by omega, M_eq_k]; rfl
                  have hr' : ([0, 0] ++ M r (n - 1))[Lval r j + 1]? = some 0 := by
                    rw [← hrest, List.getElem?_append_right (by simp [Lval]),
                        show Lval r j + 1 - ([0, 0] : List ℕ).length = (Ptop r).length + 1 by unfold Lval; rw [hMj_eq]; simp,
                        List.getElem?_append_left (by rw [hM_j1]; simp),
                        hM_j1, List.getElem?_append_left (by simp), List.getElem?_append_right (by simp)]
                    have hsub : (Ptop r).length + 1 - (Ptop r).length = 1 := by omega
                    rw [hsub]; rfl
                  rw [hl, hr']
              omega
            have he_eq : e = 3 := by omega
            have hwe_eq : w_e = [0, 0, r + 1] := by
              have hfirst_m : ((M r m').map (tau r))[0]'(by simp; exact M_length_pos hr m') = r + 1 := by
                simp [M_getElem_zero hr m', tau]; split_ifs <;> omega
              have hm_cons : (M r m').map (tau r) = (r + 1) :: ((M r m').map (tau r)).drop 1 := by
                have := List.drop_eq_getElem_cons (show 0 < ((M r m').map (tau r)).length by simp; exact M_length_pos hr m')
                simpa [hfirst_m] using this
              simp only [w_e, he_eq]
              conv_lhs => rw [hm_cons]
              rfl
            have hc_eq' : c = [r + 1, 0, 0] ++ Ptop r ++ [0, 0, r + 1] := by simp [c, hwe_eq, hMj_eq]
            have hFn1_rb : F r (n + 1) = renderBlocks r (expandWord k hk (sigmaIter k hk (2 * k + 1) [.A])) ++ [0, 0] := by
              rw [← piWord_eq_renderBlocks, piWord_sigmaIter_A_F r (2 * k + 1), show 2 * r + 1 + (2 * k + 1) = n + 1 by omega]
            rcases hpref_n1 with ⟨tail_n1, htail_n1⟩
            have hc_n1 : ((a ++ w_rest.reverse) ++ [r + 1]) ++ ([0, 0] ++ Ptop r ++ [0, 0]) ++
                ([r + 1] ++ w_rest ++ b ++ tail_n1) = F r (n + 1) := by
              rw [← htail_n1, ← hc_eq, hc_eq']; simp [List.append_assoc]
            have hrb_one : [0, 0] ++ Ptop r ++ [0, 0] = renderBlocks r [(false, ⟨2 * r, by omega⟩)] ++ [0, 0] := by
              simp [renderBlocks, blockWord, Pext_top]
            rw [hFn1_rb, hrb_one] at hc_n1
            rcases infix_renderBlocks_parse hr hc_n1 with ⟨idx, hidx_le, hpos_idx, htake_idx⟩
            simp only [List.length_singleton] at htake_idx
            set bs1 := expandWord k hk (sigmaIter k hk (2 * k + 1) [.A])
            have hidx_lt : idx < bs1.length := by
              by_contra hge
              have hle : bs1.length ≤ idx := by omega
              have : (bs1.drop idx).take 1 = [] := by rw [List.drop_eq_nil_of_le hle]; rfl
              rw [this] at htake_idx; simp at htake_idx
            have hbs_idx : bs1[idx]'hidx_lt = (false, ⟨2 * r, by omega⟩) := by
              have h1 : (bs1.drop idx).take 1 = [bs1[idx]'hidx_lt] := by
                rw [List.drop_eq_getElem_cons hidx_lt]; rfl
              rw [h1] at htake_idx; exact (List.cons.inj htake_idx).1
            have h00_sp : (renderBlocks r bs1 ++ [0, 0])[split_pos - 2]? = some 0 ∧
                (renderBlocks r bs1 ++ [0, 0])[split_pos - 1]? = some 0 := by
              rw [← hFn1_rb, hF_succ, hmid_decomp]
              have hrew : F r n ++ ((M r m').map (tau r) ++ [0, 0] ++ M r j ++ [0, 0] ++ (M r m').map (tau r)) ++ (F r n).reverse =
                  (F r n ++ (M r m').map (tau r)) ++ ([0, 0] ++ M r j ++ [0, 0] ++ (M r m').map (tau r) ++ (F r n).reverse) := by
                simp [List.append_assoc]
              rw [hrew]
              have hlen_p : (F r n ++ (M r m').map (tau r)).length = split_pos - 2 := by simp [split_pos]
              constructor
              · rw [List.getElem?_append_right (by omega), hlen_p, Nat.sub_self]; rfl
              · rw [List.getElem?_append_right (by omega), hlen_p, show split_pos - 1 - (split_pos - 2) = 1 by omega]; rfl
            rcases (renderBlocks_zero_zero_iff hr bs1 (split_pos - 2)).mp h00_sp with ⟨idx_sp, hidx_sp_le, hpos_sp⟩
            have hpos_idx' : blockPos r bs1 idx = a0 + 1 := by
              have : ((a ++ w_rest.reverse) ++ [r + 1]).length = a0 + 1 := by
                rw [List.length_append, ha0_len]; rfl
              rw [← hpos_idx, this]
            have hidx_lt_sp : idx < idx_sp := by
              by_contra hge
              by_cases heq : idx_sp = idx
              · subst heq; omega
              · have := blockPos_strictMono hr bs1 (t₁ := idx_sp) (t₂ := idx) (by omega) hidx_le; omega
            have hbp_le : blockPos r bs1 (idx + 1) ≤ blockPos r bs1 idx_sp := by
              by_cases heq : idx + 1 = idx_sp
              · rw [heq]
              · exact le_of_lt (blockPos_strictMono hr bs1 (by omega) hidx_sp_le)
            have hbp_succ : blockPos r bs1 (idx + 1) = a0 + 1 + 2 + (Ptop r).length := by
              rw [blockPos_succ r hidx_lt, hpos_idx', hbs_idx]
              unfold blockWord; simp [Pext_top]
            have hc_le_sp : a0 + c.length ≤ split_pos := by
              have hlen_c' : c.length = 6 + (Ptop r).length := by rw [hc_eq']; simp; omega
              by_contra hgt
              have heq_sp : a0 + 5 + (Ptop r).length = split_pos := by omega
              have h1_at : (F r (n + 1))[split_pos]? = some 1 := by
                rw [hF_succ, hmid_decomp]
                have hrew : F r n ++ ((M r m').map (tau r) ++ [0, 0] ++ M r j ++ [0, 0] ++ (M r m').map (tau r)) ++ (F r n).reverse =
                    (F r n ++ (M r m').map (tau r) ++ [0, 0]) ++ (M r j ++ ([0, 0] ++ (M r m').map (tau r) ++ (F r n).reverse)) := by
                  simp [List.append_assoc]
                rw [hrew, List.getElem?_append_right (by simp [split_pos]; omega)]
                have hsub : split_pos - (F r n ++ (M r m').map (tau r) ++ [0, 0]).length = 0 := by
                  simp [split_pos]; omega
                rw [hsub, List.getElem?_append_left (M_length_pos hr j),
                    List.getElem?_eq_getElem (M_length_pos hr j), M_getElem_zero hr j]
              have hr1_at : (F r (n + 1))[split_pos]? = some (r + 1) := by
                rw [← htail_n1, ← hc_eq, hc_eq']
                rw [show (a ++ w_rest.reverse) ++ ([r + 1, 0, 0] ++ Ptop r ++ [0, 0, r + 1]) ++ (w_rest ++ b) ++ tail_n1 =
                      (a ++ w_rest.reverse) ++ (([r + 1, 0, 0] ++ Ptop r) ++ ([0, 0, r + 1] ++ (w_rest ++ b ++ tail_n1))) by
                    simp [List.append_assoc],
                    List.getElem?_append_right (by rw [ha0_len]; omega), ha0_len,
                    show split_pos - a0 = 5 + (Ptop r).length by omega,
                    List.getElem?_append_right (by simp; omega)]
                have hsub : 5 + (Ptop r).length - ([r + 1, 0, 0] ++ Ptop r).length = 2 := by simp; omega
                rw [hsub]; rfl
              rw [h1_at] at hr1_at; simp at hr1_at; omega
            have hn_eq_j3 : 2 * (2 * r + 1) + 1 + 2 * r = n := by omega
            exact F_no_r100Ptop00r1 hr (by rw [hn_eq_j3, ← hc_eq']; exact hc_in_split_imp_Fn hc_le_sp)
          · have hjk : 2 * r + 1 ≤ j := by omega
            have hge_d : Lval r j + 2 ≤ d_min := by
              by_contra hlt
              rcases (show d_min = Lval r j ∨ d_min = Lval r j + 1 by omega) with heq | heq
              · apply hd_ne; rw [heq]
                have hlen_j : ([0, 0] ++ M r j).length = Lval r j := by unfold Lval; simp
                have hl : ([0, 0] ++ M r j ++ [0, 0] ++ (M r m').map (tau r))[Lval r j]? = some 0 := by
                  rw [show [0, 0] ++ M r j ++ [0, 0] ++ (M r m').map (tau r) =
                        ([0, 0] ++ M r j) ++ ([0, 0] ++ (M r m').map (tau r)) by simp [List.append_assoc],
                      List.getElem?_append_right (by omega), hlen_j, Nat.sub_self]; rfl
                rcases M_prefix_le hr (show j + 1 ≤ n - 1 by omega) with ⟨rest, hrest⟩
                have hM_j1 := M_succ_ge_k (r := r) (n := j) hjk
                have hr' : ([0, 0] ++ M r (n - 1))[Lval r j]? = some 0 := by
                  rw [← hrest, List.getElem?_append_right (by simp [Lval]),
                      show Lval r j - ([0, 0] : List ℕ).length = (M r j).length by unfold Lval; simp,
                      List.getElem?_append_left (by rw [hM_j1]; simp),
                      hM_j1]; simp only [List.append_assoc]
                  rw [List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
                rw [hl, hr']
              · apply hd_ne; rw [heq]
                have hlen_j : ([0, 0] ++ M r j).length = Lval r j := by unfold Lval; simp
                have hl : ([0, 0] ++ M r j ++ [0, 0] ++ (M r m').map (tau r))[Lval r j + 1]? = some 0 := by
                  rw [show [0, 0] ++ M r j ++ [0, 0] ++ (M r m').map (tau r) =
                        ([0, 0] ++ M r j) ++ ([0, 0] ++ (M r m').map (tau r)) by simp [List.append_assoc],
                      List.getElem?_append_right (by omega), hlen_j,
                      show Lval r j + 1 - Lval r j = 1 by omega]; rfl
                rcases M_prefix_le hr (show j + 1 ≤ n - 1 by omega) with ⟨rest, hrest⟩
                have hM_j1 := M_succ_ge_k (r := r) (n := j) hjk
                have hr' : ([0, 0] ++ M r (n - 1))[Lval r j + 1]? = some 0 := by
                  rw [← hrest, List.getElem?_append_right (by simp [Lval]),
                      show Lval r j + 1 - ([0, 0] : List ℕ).length = (M r j).length + 1 by unfold Lval; simp,
                      List.getElem?_append_left (by rw [hM_j1]; simp),
                      hM_j1]; simp only [List.append_assoc]
                  rw [List.getElem?_append_right (by omega), show (M r j).length + 1 - (M r j).length = 1 by omega]; rfl
                rw [hl, hr']
            rcases hpref_n1 with ⟨tail_n1, htail_n1⟩
            have hc_n1 : (a ++ w_rest.reverse) ++ c ++ (w_rest ++ b ++ tail_n1) =
                F r (2 * (2 * r + 1) + 1 + j + 1) := by
              rw [show 2 * (2 * r + 1) + 1 + j + 1 = n + 1 by omega, ← htail_n1, ← hc_eq]
              simp [List.append_assoc]
            have hm'_r : 2 * r + 1 + j = m' := by omega
            have hn1_r : 2 * (2 * r + 1) + j = n - 1 := by omega
            have hc_n1' : (a ++ w_rest.reverse) ++
                ((([0, 0] ++ (M r (2 * r + 1 + j)).map (tau r)).take (d_min - Lval r j + 1)).reverse ++
                  M r j ++ ([0, 0] ++ (M r (2 * r + 1 + j)).map (tau r)).take (d_min - Lval r j + 1)) ++
                (w_rest ++ b ++ tail_n1) = F r (2 * (2 * r + 1) + 1 + j + 1) := by
              rw [hm'_r]; exact hc_n1
            exact F_isRich_step_E_jk hr hjk hd_lt hge_d (by rwa [hm'_r, hn1_r]) hc_n1'
              (by rw [ha0_len, hm'_r, ← hj_eq]; omega)
  have hnot_mid : ¬ (mid <:+: (F r n ++ mid).dropLast) := by
    have hc := hcenter mid.length hlcp_lt (le_refl _)
    dsimp only at hc
    have hs_eq : mid.length - ((M r m').length + 2 + (M r j).length) = (M r m').length + 2 := by
      rw [hmid_decomp]; simp; omega
    have hw_eq : ([0, 0] ++ (M r m').map (tau r)).take (mid.length - ((M r m').length + 2 + (M r j).length)) =
        [0, 0] ++ (M r m').map (tau r) := by
      rw [hs_eq, List.take_of_length_le (by simp)]
    have hu_eq : (([0, 0] ++ (M r m').map (tau r)).take (mid.length - ((M r m').length + 2 + (M r j).length))).reverse ++
        M r j ++ ([0, 0] ++ (M r m').map (tau r)).take (mid.length - ((M r m').length + 2 + (M r j).length)) = mid := by
      rw [hw_eq, List.reverse_append]
      have hpal : ((M r m').map (tau r)).reverse = (M r m').map (tau r) := by
        rw [← List.map_reverse, M_isPal hr m']
      rw [hpal, hmid_decomp]; simp [List.append_assoc]
    rw [hu_eq, List.take_length] at hc
    exact hc.2.2.2
  refine ⟨?_, hnot_mid⟩
  rw [isRich_iff_hasUniPalSuffix]
  have hbase := (isRich_iff_hasUniPalSuffix _).mp ih
  intro m hm1 hmle
  by_cases hle0 : m ≤ (F r n).length
  · rw [List.take_append_of_le_length hle0]; exact hbase m hm1 hle0
  · set t := m - (F r n).length
    have ht1 : 1 ≤ t := by omega
    have htle : t ≤ mid.length := by
      change m ≤ (F r n ++ mid).length at hmle
      rw [List.length_append] at hmle; omega
    rw [List.take_append, List.take_of_length_le (by omega)]
    by_cases ht_lcp : t ≤ lcp
    · apply F_reflect_suffix hr (by omega) ht1 htle
      have htake_eq : mid.take t = ((M r m').map (tau r) ++ [0, 0] ++ M r (n - 1) ++ [0, 0]).take t := by
        calc mid.take t = (mid.take lcp).take t := by rw [List.take_take, min_eq_left ht_lcp]
          _ = (((M r m').map (tau r) ++ [0, 0] ++ M r (n - 1) ++ [0, 0]).take lcp).take t := by rw [hagree_lcp]
          _ = _ := by rw [List.take_take, min_eq_left ht_lcp]
      rw [show (M r (n - (2 * r + 1))).map (tau r) = mid from rfl, htake_eq,
          show n - 1 - (2 * r + 1) = m' by omega]
      have hrev_wing : ((M r m').map (tau r) ++ [0, 0] ++ M r (n - 1) ++ [0, 0]).reverse =
          F r (n - 1) ++ (M r m').map (tau r) := by
        have h1 : (F r (n - 1) ++ (M r m').map (tau r)).reverse =
            (M r m').map (tau r) ++ [0, 0] ++ M r (n - 1) ++ [0, 0] := by
          rw [List.reverse_append, F_isPal hr (n - 1), ← List.map_reverse, M_isPal hr m']
          unfold F; simp [List.append_assoc]
        rw [← h1, List.reverse_reverse]
      rcases List.take_prefix t ((M r m').map (tau r) ++ [0, 0] ++ M r (n - 1) ++ [0, 0]) with ⟨s, hs⟩
      refine ⟨s.reverse, ?_⟩
      have h := congrArg List.reverse hs
      rw [List.reverse_append, hrev_wing] at h
      exact h
    · exact ⟨_, hcenter t (by omega) htle⟩

/-- **Lemma 3 (Core):** `F r n` is rich for EVERY `n : ℕ` (`r ≥ 2`). -/
theorem F_isRich {r : ℕ} (hr : 2 ≤ r) (n : ℕ) : IsRich (F r n) := by
  set k := 2 * r + 1
  have hk : 1 ≤ k := by omega
  induction n with
  | zero => exact F_isRich_base hr (by omega)
  | succ n ih =>
    by_cases hbase : n + 1 ≤ k
    · exact F_isRich_base hr hbase
    · have hnk : k ≤ n := by omega
      let mid := (M r (n - k)).map (tau r)
      have hmid_ne : mid ≠ [] := List.ne_nil_of_length_pos (by simp [mid]; exact M_length_pos hr (n - k))
      have hmid_pal : IsPal mid := by
        unfold IsPal mid; rw [← List.map_reverse, M_isPal hr (n - k)]
      have hF_succ : F r (n + 1) = F r n ++ mid ++ (F r n).reverse := by
        rw [F_isPal hr n]
        unfold F mid
        rw [M_succ_ge_k hnk]
        simp [k, List.append_assoc]
      rw [hF_succ]
      -- Unified helper: for n ≥ k + 1 and 1 ≤ t ≤ mid.length, if (mid.take t).reverse <:+ F r (n - 1) ++ (M r (n - 1 - k)).map (tau r),
      -- then u = (mid.take t).reverse ++ F r (n - 1) ++ mid.take t is a unioccurrent palindromic suffix of F r n ++ mid.take t!
      have hreflect : ∀ (hn1 : k + 1 ≤ n) (t : ℕ) (ht1 : 1 ≤ t) (htle : t ≤ mid.length)
          (hsuf : (mid.take t).reverse <:+ F r (n - 1) ++ (M r (n - 1 - k)).map (tau r)),
          ∃ u, u ≠ [] ∧ IsPal u ∧ u <:+ F r n ++ mid.take t ∧ ¬ (u <:+: (F r n ++ mid.take t).dropLast) := by
        intro hn1 t ht1 htle hsuf
        let u := (mid.take t).reverse ++ F r (n - 1) ++ mid.take t
        refine ⟨u, by simp [u, F], ?_, ?_, ?_⟩
        · simpa [u, List.append_assoc, List.reverse_reverse] using
            isPal_append_reverse (mid.take t).reverse (F r (n - 1)) (F_isPal hr (n - 1))
        · rcases hsuf with ⟨pref, hpref⟩
          refine ⟨pref, ?_⟩
          have hFn_eq : F r n = F r (n - 1) ++ (M r (n - 1 - k)).map (tau r) ++ F r (n - 1) := by
            have := M_succ_ge_k (r := r) (n := n - 1) (by omega)
            rw [show n - 1 + 1 = n by omega] at this
            unfold F; rw [this]; simp [k, List.append_assoc]
          rw [hFn_eq, ← hpref]
          simp [u, List.append_assoc]
        · rintro ⟨a, b, hab⟩
          have hne_t : mid.take t ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
          rw [List.dropLast_append_of_ne_nil hne_t] at hab
          have hlen_t : (mid.take t).length = t := List.length_take_of_le htle
          have hlen_ab : a.length + t + (F r (n - 1)).length + t + b.length = (F r n).length + t - 1 := by
            have := congrArg List.length hab
            simp only [u, List.length_append, List.length_reverse, hlen_t, List.length_dropLast] at this
            omega
          have htake_F : (F r n ++ (mid.take t).dropLast).take (F r n).length = F r n := List.take_left
          have h1 := congrArg (List.take (F r n).length) hab
          rw [htake_F] at h1
          have hpre_end : (a ++ (mid.take t).reverse ++ F r (n - 1)).length ≤ (F r n).length := by
            simp only [List.length_append, List.length_reverse, hlen_t]; omega
          have h2 : (a ++ u ++ b).take (F r n).length =
              (a ++ (mid.take t).reverse) ++ F r (n - 1) ++
                (mid.take t ++ b).take ((F r n).length - (a ++ (mid.take t).reverse ++ F r (n - 1)).length) := by
            have hrew : a ++ u ++ b = (a ++ (mid.take t).reverse ++ F r (n - 1)) ++ (mid.take t ++ b) := by
              simp [u, List.append_assoc]
            rw [hrew, List.take_append, List.take_of_length_le hpre_end]
          rw [h2] at h1
          rcases F_pred_no_interior_occ hr (by omega) h1 with hpre0 | hsuf0
          · have hlen0 := congrArg List.length hpre0
            simp only [List.length_append, List.length_reverse, hlen_t, List.length_nil] at hlen0
            omega
          · have hlen_s := congrArg List.length hsuf0
            have hlen_tb : (F r n).length - (a ++ (mid.take t).reverse ++ F r (n - 1)).length ≤ (mid.take t ++ b).length := by
              simp only [List.length_append, List.length_reverse, hlen_t]; omega
            rw [List.length_take_of_le hlen_tb] at hlen_s
            simp only [List.length_append, List.length_reverse, hlen_t, List.length_nil] at hlen_s
            omega
      -- Helper to close by IsRich.palClosure once we prove (1) IsRich (F r n ++ mid) and (2) ¬ (mid <:+: (F r n ++ mid).dropLast)
      suffices hboth : IsRich (F r n ++ mid) ∧ ¬ (mid <:+: (F r n ++ mid).dropLast) by
        exact hboth.1.palClosure hmid_ne hmid_pal hboth.2
      -- Case split on n:
      -- (A) n = k: mid = [r + 1]
      by_cases hA : n = k
      · have hmid_eq : mid = [r + 1] := by
          simp only [mid, hA, Nat.sub_self, M_lt_k (show 0 < 2 * r + 1 by omega), Pext_lt (show 0 < 2 * r by omega),
              P_zero, List.map_cons, List.map_nil, tau]
          split_ifs <;> simp <;> omega
        have hr1_not : r + 1 ∉ F r n := by
          intro hmem
          rw [hA] at hmem
          unfold F at hmem
          rw [M_eq_k] at hmem
          unfold Ptop2 at hmem
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Nat.succ_ne_zero, false_or] at hmem
          rcases hmem with h | h <;> (have := Ptop_mem_lt hr h; omega)
        have hnot : ¬ (mid <:+: (F r n ++ mid).dropLast) := by
          rw [hmid_eq, List.dropLast_concat]
          intro hinf; exact hr1_not (singleton_infix_iff.mp hinf)
        refine ⟨?_, hnot⟩
        rw [hmid_eq]
        exact ih.append_singleton [r + 1] (by simp) rfl ⟨F r n, by simp⟩
          (fun hinf => hr1_not (singleton_infix_iff.mp hinf))
      · -- Now n ≥ k + 1!
        have hn1 : k + 1 ≤ n := by omega
        -- (B) k + 1 ≤ n ≤ 2 * k - 2 (i.e. 1 ≤ n - k ≤ 2 * r - 1): mid = (P r j).map (tau r)
        by_cases hB : n - k < 2 * r
        · set j := n - k
          have hj1 : 1 ≤ j := by omega
          have hmid_P : mid = (P r j).map (tau r) := by
            show (M r j).map (tau r) = (P r j).map (tau r)
            rw [M_lt_k (show j < 2 * r + 1 by omega), Pext_lt hB]
          have hmid_rich : IsRich mid := by
            rw [hmid_P]
            exact ((B_R_isRich hr).2.of_infix (P_prefix_R hr hB).isInfix).map (tau_injective r)
          have hmid_gt_r : ∀ c ∈ mid, r < c := by
            intro c hc
            rw [hmid_P, List.mem_map] at hc
            rcases hc with ⟨a, ha, rfl⟩
            have hb := P_mem_bounds hr hB ha
            unfold tau; split_ifs <;> omega
          have hprev_mid : (M r (n - 1 - k)).map (tau r) = (P r (j - 1)).map (tau r) := by
            rw [show n - 1 - k = j - 1 by omega, M_lt_k (by omega), Pext_lt (by omega)]
          have hprev_pref : (P r (j - 1)).map (tau r) <+: mid := by
            rw [hmid_P]
            rcases P_prefix_le hr (show j - 1 ≤ j by omega) hB with ⟨s, hs⟩
            exact ⟨s.map (tau r), by rw [← List.map_append, hs]⟩
          -- Every Q-block in F r n has index < j, so is a prefix of (P r (j - 1)).map (tau r)!
          have hFn_Q_sub : ∀ u, u ≠ [] → (∀ c ∈ u, r < c) → u <:+: F r n →
              u <:+: (P r (j - 1)).map (tau r) := by
            intro u hu_ne hgt hu_inf
            have hno0 : 0 ∉ u := fun h => by have := hgt 0 h; omega
            have hFn_rb : F r n = renderBlocks r (expandWord k hk (sigmaIter k hk j [.A])) ++ [0, 0] := by
              rw [← piWord_eq_renderBlocks, piWord_sigmaIter_A_F r j, show k + j = n by omega]
            rw [hFn_rb] at hu_inf
            rcases zero_free_infix_renderBlocks hr hu_ne hno0 hu_inf with ⟨b, hb_mem, hu_b⟩
            -- b must have b.1 = true (otherwise blockWord r b has letters ≤ r!)
            have hb1 : b.1 = true := by
              cases h1 : b.1 with
              | true => rfl
              | false =>
                exfalso
                obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil u hu_ne
                have hc_b : c ∈ blockWord r b := hu_b.subset hc
                unfold blockWord at hc_b
                simp only [h1, Bool.false_eq_true, ↓reduceIte] at hc_b
                have := Pext_mem_lt hr hc_b
                have := hgt c hc
                omega
            -- Since b ∈ expandWord (sigmaIter j [.A]), it comes from some x ∈ sigmaIter j [.A]!
            unfold expandWord at hb_mem
            rw [List.mem_flatMap] at hb_mem
            rcases hb_mem with ⟨x, hx_mem, hb_x⟩
            have hbounds := sigmaIter_A_mem_bounds k hk j
            cases x with
            | A => simp [expandSym] at hb_x; rw [hb_x] at hb1; simp at hb1
            | alpha i => simp [expandSym] at hb_x; rw [hb_x] at hb1; simp at hb1
            | B => exact absurd (hbounds.2.1 hx_mem) (by omega)
            | beta i =>
              have hi_lt : i.val < j := hbounds.1 i hx_mem
              simp [expandSym] at hb_x
              rw [hb_x] at hu_b
              have hbw : blockWord r (true, i) = (P r i.val).map (tau r) := by
                unfold blockWord; simp [Pext_lt (show i.val < 2 * r by omega)]
              rw [hbw] at hu_b
              rcases P_prefix_le hr (show i.val ≤ j - 1 by omega) (by omega) with ⟨s, hs⟩
              exact hu_b.trans ⟨[], s.map (tau r), by rw [List.nil_append, ← List.map_append, hs]⟩
          have hnot_mid : ¬ (mid <:+: (F r n ++ mid).dropLast) := by
            intro hinf
            rw [List.dropLast_append_of_ne_nil hmid_ne] at hinf
            -- mid is 0-free, and F r n ends in [0, 0], so mid <:+: F r n ∨ mid <:+: mid.dropLast!
            rcases hinf with ⟨a, b, hab⟩
            by_cases ha_le : a.length + mid.length ≤ (F r n).length
            · have hmid_Fn : mid <:+: F r n := by
                have h1 := congrArg (List.take (F r n).length) hab
                rw [List.take_left] at h1
                have h2 : (a ++ mid ++ b).take (F r n).length =
                    a ++ mid ++ b.take ((F r n).length - (a.length + mid.length)) := by
                  rw [List.take_append, List.take_of_length_le (by simp; omega)]
                  simp [List.length_append]
                rw [h2] at h1
                exact ⟨a, b.take ((F r n).length - (a.length + mid.length)), h1⟩
              have hsub := hFn_Q_sub mid hmid_ne hmid_gt_r hmid_Fn
              have hle := hsub.length_le
              rw [hmid_P, List.length_map, List.length_map] at hle
              have hlt := P_length_lt_succ hr (show (j - 1) + 1 < 2 * r by omega)
              rw [show j - 1 + 1 = j by omega] at hlt
              omega
            · by_cases ha_ge : (F r n).length ≤ a.length
              · have hlen := congrArg List.length hab
                simp only [List.length_append, List.length_dropLast] at hlen
                have := List.length_pos_iff_ne_nil.mpr hmid_ne
                omega
              · -- Crosses boundary: index (F r n).length - 1 is 0 and lies inside mid!
                have h0_mem : 0 ∈ mid := by
                  have hget := congrArg (fun l => l[(F r n).length - 1]?) hab
                  have hFn_last : (F r n ++ mid.dropLast)[(F r n).length - 1]? = some 0 := by
                    rw [List.getElem?_append_left (by unfold F; simp)]
                    unfold F; rw [List.getElem?_append_right (by simp)]
                    have : ([0, 0] ++ M r n ++ [0, 0]).length - 1 - ([0, 0] ++ M r n).length = 1 := by simp
                    rw [this]; rfl
                  rw [hFn_last, List.append_assoc, List.getElem?_append_right (by omega),
                      List.getElem?_append_left (by omega)] at hget
                  exact List.mem_of_getElem? hget
                have := hmid_gt_r 0 h0_mem; omega
          refine ⟨?_, hnot_mid⟩
          rw [isRich_iff_hasUniPalSuffix]
          have hbase := (isRich_iff_hasUniPalSuffix _).mp ih
          intro m hm1 hmle
          by_cases hle0 : m ≤ (F r n).length
          · rw [List.take_append_of_le_length hle0]; exact hbase m hm1 hle0
          · set t := m - (F r n).length
            have ht1 : 1 ≤ t := by omega
            have htle : t ≤ mid.length := by simp at hmle; omega
            rw [List.take_append, List.take_of_length_le (by omega)]
            by_cases ht_lcp : t ≤ (P r (j - 1)).length
            · apply hreflect hn1 t ht1 htle
              have htake_eq : mid.take t = ((P r (j - 1)).map (tau r)).take t := by
                rcases hprev_pref with ⟨s, hs⟩
                rw [← hs, List.take_append_of_le_length (by simp; omega)]
              rw [htake_eq, hprev_mid]
              have hpal_prev : IsPal ((P r (j - 1)).map (tau r)) := by
                unfold IsPal; rw [← List.map_reverse, P_isPal hr (by omega)]
              have hsuf1 : (((P r (j - 1)).map (tau r)).take t).reverse <:+ (P r (j - 1)).map (tau r) := by
                rcases List.take_prefix t ((P r (j - 1)).map (tau r)) with ⟨s, hs⟩
                refine ⟨s.reverse, ?_⟩
                have h := congrArg List.reverse hs
                rw [List.reverse_append, hpal_prev] at h; exact h
              rcases hsuf1 with ⟨s, hs⟩
              exact ⟨F r (n - 1) ++ s, by rw [List.append_assoc, hs]⟩
            · -- t > |P r (j - 1)|: take unioccurrent pal suffix u of mid.take t!
              rcases (isRich_iff_hasUniPalSuffix _).mp hmid_rich t ht1 htle with
                ⟨u, hu_ne, hu_pal, hu_suf, hu_uni⟩
              refine ⟨u, hu_ne, hu_pal, ?_, ?_⟩
              · rcases hu_suf with ⟨s, hs⟩
                exact ⟨F r n ++ s, by rw [List.append_assoc, hs]⟩
              · have hu_gt : ∀ c ∈ u, r < c := fun c hc => hmid_gt_r c (List.mem_of_mem_take (hu_suf.subset hc))
                have hne_t : mid.take t ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
                rw [List.dropLast_append_of_ne_nil hne_t]
                rintro ⟨a, b, hab⟩
                by_cases ha_le : a.length + u.length ≤ (F r n).length
                · have hu_Fn : u <:+: F r n := by
                    have h1 := congrArg (List.take (F r n).length) hab
                    rw [List.take_left] at h1
                    have h2 : (a ++ u ++ b).take (F r n).length =
                        a ++ u ++ b.take ((F r n).length - (a.length + u.length)) := by
                      rw [List.take_append, List.take_of_length_le (by simp; omega)]
                      simp [List.length_append]
                    rw [h2] at h1
                    exact ⟨a, b.take ((F r n).length - (a.length + u.length)), h1⟩
                  have hu_prev : u <:+: (P r (j - 1)).map (tau r) := hFn_Q_sub u hu_ne hu_gt hu_Fn
                  have hprev_in_dl : (P r (j - 1)).map (tau r) <+: (mid.take t).dropLast := by
                    rcases hprev_pref with ⟨s, hs⟩
                    refine ⟨((mid.take t).dropLast).drop ((P r (j - 1)).map (tau r)).length, ?_⟩
                    have htake_prev : ((mid.take t).dropLast).take ((P r (j - 1)).map (tau r)).length =
                        (P r (j - 1)).map (tau r) := by
                      rw [List.dropLast_eq_take, List.take_take, min_eq_left (by simp [htle]; omega),
                          List.take_take, min_eq_left (by simp; omega), ← hs, List.take_left]
                    conv_lhs => arg 1; rw [← htake_prev]
                    exact List.take_append_drop _ _
                  exact hu_uni (hu_prev.trans hprev_in_dl.isInfix)
                · by_cases ha_ge : (F r n).length ≤ a.length
                  · apply hu_uni
                    refine ⟨a.drop (F r n).length, b, ?_⟩
                    have h1 := congrArg (List.drop (F r n).length) hab
                    rw [List.drop_left] at h1
                    have h2 : (a ++ u ++ b).drop (F r n).length = a.drop (F r n).length ++ u ++ b := by
                      rw [List.append_assoc, List.drop_append_of_le_length ha_ge, List.append_assoc]
                    rw [h2] at h1; exact h1
                  · have h0_mem : 0 ∈ u := by
                      have hget := congrArg (fun l => l[(F r n).length - 1]?) hab
                      have hFn_last : (F r n ++ (mid.take t).dropLast)[(F r n).length - 1]? = some 0 := by
                        rw [List.getElem?_append_left (by unfold F; simp)]
                        unfold F; rw [List.getElem?_append_right (by simp)]
                        have : ([0, 0] ++ M r n ++ [0, 0]).length - 1 - ([0, 0] ++ M r n).length = 1 := by simp
                        rw [this]; rfl
                      rw [hFn_last, List.append_assoc, List.getElem?_append_right (by omega),
                          List.getElem?_append_left (by omega)] at hget
                      exact List.mem_of_getElem? hget
                    have := hu_gt 0 h0_mem; omega
        · -- (C) n - k = 2 * r (i.e. n = 2*k - 1): mid = τ(R r) ++ [0] ++ τ(R r)
          by_cases hC : n - k = 2 * r
          · have hn_eq : n = 2 * k - 1 := by omega
            have hmid_eq : mid = (R r).map (tau r) ++ [0] ++ (R r).map (tau r) := by
              simp only [mid, hC, M_lt_k (show 2 * r < 2 * r + 1 by omega), Pext_top, Ptop,
                  List.map_append, List.map_cons, List.map_nil, tau_zero]
            have hprev_eq : (M r (n - 1 - k)).map (tau r) = (R r).map (tau r) := by
              rw [show n - 1 - k = 2 * r - 1 by omega, M_lt_k (by omega), Pext_lt (by omega), P_last hr]
            have hR_no0 : 0 ∉ (R r).map (tau r) := by
              intro h; rw [List.mem_map] at h
              rcases h with ⟨a, ha, h0⟩
              have hb := R_mem_bounds hr ha
              unfold tau at h0; split_ifs at h0 <;> omega
            have hR_pal : IsPal ((R r).map (tau r)) := by
              unfold IsPal; rw [← List.map_reverse, R_isPal hr]
            have hR_first : ((R r).map (tau r))[0]'(by simp; have := R_length_ge_sixteen hr; omega) = r + 1 := by
              simp [R_getElem_zero hr, tau]; split_ifs <;> omega
            -- [r + 1, 0, r + 1] does NOT occur in F r (2k - 1)!
            have hno_r10r1 : ¬ ([r + 1, 0, r + 1] <:+: F r n) := by
              intro hinf
              have hno00 : ¬ ([0, 0] <:+: ([r + 1, 0, r + 1] : List ℕ)) := by
                rintro ⟨s, t, hst⟩
                have hlen := congrArg List.length hst
                simp at hlen
                rcases (show s.length = 0 ∨ s.length = 1 by omega) with hs0 | hs1
                · have hs : s = [] := List.eq_nil_of_length_eq_zero hs0
                  subst hs; simp at hst
                · rcases List.length_eq_one_iff.mp hs1 with ⟨x, rfl⟩
                  simp at hst
              have hFn_rb : F r n = renderBlocks r (expandWord k hk (sigmaIter k hk (2 * r) [.A])) ++ [0, 0] := by
                rw [← piWord_eq_renderBlocks, piWord_sigmaIter_A_F r (2 * r), show k + 2 * r = n by omega]
              rw [hFn_rb] at hinf
              rcases factor_no_zero_zero_in_block hr hinf hno00 with hle1 | ⟨b, hb_mem, hsub⟩
              · simp at hle1
              · -- [r+1, 0, r+1] <:+: [0] ++ blockWord r b ++ [0] implies [r+1, 0, r+1] <:+: blockWord r b!
                have hsub_bw : [r + 1, 0, r + 1] <:+: blockWord r b := by
                  rcases hsub with ⟨s, t, hst⟩
                  have hs1 : 1 ≤ s.length := by
                    by_contra h0; have hs : s = [] := List.eq_nil_of_length_eq_zero (by omega)
                    subst hs; simp at hst
                  have ht1 : 1 ≤ t.length := by
                    by_contra h0; have ht : t = [] := List.eq_nil_of_length_eq_zero (by omega)
                    subst ht
                    have hget := congrArg (fun l => l[l.length - 1]?) hst
                    simp only [List.append_nil] at hget
                    have hl : (s ++ [r + 1, 0, r + 1])[(s ++ [r + 1, 0, r + 1]).length - 1]? = some (r + 1) := by
                      rw [List.getElem?_append_right (by simp)]
                      have : (s ++ [r + 1, 0, r + 1]).length - 1 - s.length = 2 := by simp
                      rw [this]; rfl
                    have hr' : ([0] ++ blockWord r b ++ [0])[([0] ++ blockWord r b ++ [0]).length - 1]? = some 0 := by
                      rw [List.getElem?_append_right (by simp)]
                      have : ([0] ++ blockWord r b ++ [0]).length - 1 - ([0] ++ blockWord r b).length = 0 := by simp
                      rw [this]; rfl
                    rw [hl, hr'] at hget; simp at hget
                  refine ⟨s.drop 1, t.dropLast, ?_⟩
                  have h1 := congrArg (fun l => (l.drop 1).dropLast) hst
                  have hdrop1 : (s ++ [r + 1, 0, r + 1] ++ t).drop 1 = s.drop 1 ++ [r + 1, 0, r + 1] ++ t := by
                    rw [List.append_assoc, List.drop_append_of_le_length hs1, List.append_assoc]
                  have hdl : (s.drop 1 ++ [r + 1, 0, r + 1] ++ t).dropLast =
                      s.drop 1 ++ [r + 1, 0, r + 1] ++ t.dropLast :=
                    List.dropLast_append_of_ne_nil (List.ne_nil_of_length_pos (by omega))
                  have hrhs : (([0] ++ blockWord r b ++ [0]).drop 1).dropLast = blockWord r b := by
                    simp [List.dropLast_concat]
                  rw [hdrop1, hdl, hrhs] at h1; exact h1
                have hr1_in : r + 1 ∈ blockWord r b := hsub_bw.subset (by simp)
                have h0_in : 0 ∈ blockWord r b := hsub_bw.subset (by simp)
                unfold expandWord at hb_mem
                rw [List.mem_flatMap] at hb_mem
                rcases hb_mem with ⟨x, hx_mem, hb_x⟩
                have hbounds := sigmaIter_A_mem_bounds k hk (2 * r)
                cases x with
                | A =>
                  simp [expandSym] at hb_x; rw [hb_x] at hr1_in
                  unfold blockWord at hr1_in; simp at hr1_in
                  have := Pext_mem_lt hr hr1_in; omega
                | alpha i =>
                  simp [expandSym] at hb_x; rw [hb_x] at hr1_in
                  unfold blockWord at hr1_in; simp at hr1_in
                  have := Pext_mem_lt hr hr1_in; omega
                | B => exact absurd (hbounds.2.1 hx_mem) (by omega)
                | beta i =>
                  have hi_lt : i.val < 2 * r := hbounds.1 i hx_mem
                  simp [expandSym] at hb_x; rw [hb_x] at h0_in
                  unfold blockWord at h0_in; simp [Pext_lt hi_lt] at h0_in
                  rcases h0_in with ⟨a, ha, h0⟩
                  have hb := P_mem_bounds hr hi_lt ha
                  unfold tau at h0; split_ifs at h0 <;> omega
            -- Unified center-palindrome helper for (R r).length + 1 < t ≤ mid.length:
            have hcenter : ∀ t, (R r).length + 1 < t → t ≤ mid.length →
                let e := t - ((R r).length + 1)
                let u := (((R r).map (tau r)).take e).reverse ++ [0] ++ ((R r).map (tau r)).take e
                u ≠ [] ∧ IsPal u ∧ u <:+ F r n ++ mid.take t ∧ ¬ (u <:+: (F r n ++ mid.take t).dropLast) := by
              intro t ht_gt htle
              set e := t - ((R r).length + 1)
              have he1 : 1 ≤ e := by omega
              have hele : e ≤ (R r).length := by rw [hmid_eq] at htle; simp at htle; omega
              let u := (((R r).map (tau r)).take e).reverse ++ [0] ++ ((R r).map (tau r)).take e
              refine ⟨by simp [u], ?_, ?_, ?_⟩
              · simpa [u, List.append_assoc, List.reverse_reverse] using
                  isPal_append_reverse (((R r).map (tau r)).take e).reverse [0] rfl
              · have htake_mid : mid.take t = (R r).map (tau r) ++ [0] ++ ((R r).map (tau r)).take e := by
                  rw [hmid_eq, List.take_append, List.take_of_length_le (by simp; omega)]
                  simp [e, List.length_append]
                rw [htake_mid]
                refine ⟨F r n ++ ((R r).map (tau r)).take ((R r).length - e), ?_⟩
                have hrev : (((R r).map (tau r)).take e).reverse = ((R r).map (tau r)).drop ((R r).length - e) := by
                  have h1 : (((R r).map (tau r)).take e).reverse =
                      (((R r).map (tau r)).reverse.take e).reverse := by rw [hR_pal]
                  rw [h1, List.reverse_take, List.reverse_reverse, List.length_reverse, List.length_map]
                simp only [u, hrev, ← List.append_assoc]
                rw [List.append_assoc (F r n), List.take_append_drop]
              · rintro ⟨a, b, hab⟩
                have hne_t : mid.take t ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
                rw [List.dropLast_append_of_ne_nil hne_t] at hab
                have htake_dl : (mid.take t).dropLast = (R r).map (tau r) ++ [0] ++ (((R r).map (tau r)).take e).dropLast := by
                  have htake_mid : mid.take t = (R r).map (tau r) ++ [0] ++ ((R r).map (tau r)).take e := by
                    rw [hmid_eq, List.take_append, List.take_of_length_le (by simp; omega)]
                    simp [e, List.length_append]
                  rw [htake_mid, List.dropLast_append_of_ne_nil (List.ne_nil_of_length_pos (by simp; omega))]
                rw [htake_dl] at hab
                -- Look at the [r+1, 0, r+1] centered at index a.length + e in u!
                have hlen_te : (((R r).map (tau r)).take e).length = e := by simp [hele]
                have hr10r1_at : ∀ off, off < 3 →
                    (F r n ++ ((R r).map (tau r) ++ [0] ++ (((R r).map (tau r)).take e).dropLast))[a.length + e - 1 + off]? =
                      ([r + 1, 0, r + 1] : List ℕ)[off]? := by
                  intro off hoff
                  rw [← hab, List.append_assoc, List.getElem?_append_right (by omega),
                      show a.length + e - 1 + off - a.length = e - 1 + off by omega,
                      List.getElem?_append_left (by simp [u, hlen_te]; omega)]
                  rcases (show off = 0 ∨ off = 1 ∨ off = 2 by omega) with rfl | rfl | rfl
                  · rw [Nat.add_zero, List.append_assoc, List.getElem?_append_left (by simp [hlen_te]; omega),
                        List.getElem?_eq_getElem (by simp [hlen_te]; omega), List.getElem_reverse]
                    simp [hlen_te, hR_first]
                  · rw [show e - 1 + 1 = e by omega, List.append_assoc,
                        List.getElem?_append_right (by simp [hlen_te]), List.length_reverse, hlen_te, Nat.sub_self]
                    rfl
                  · rw [show e - 1 + 2 = e + 1 by omega, List.append_assoc,
                        List.getElem?_append_right (by simp [hlen_te]), List.length_reverse, hlen_te,
                        show e + 1 - e = 1 by omega]
                    change (((R r).map (tau r)).take e)[0]? = some (r + 1)
                    rw [List.getElem?_take_of_lt (by omega),
                        List.getElem?_eq_getElem (by simp; have := R_length_ge_sixteen hr; omega), hR_first]
                -- Position a.length + e has value 0 and both neighbors are r + 1!
                have h0_pos := hr10r1_at 1 (by omega)
                rw [show a.length + e - 1 + 1 = a.length + e by omega] at h0_pos
                have hpos_ge : (F r n).length ≤ a.length + e - 1 := by
                  by_contra hlt
                  by_cases hle : a.length + e + 2 ≤ (F r n).length
                  · apply hno_r10r1
                    refine ⟨(F r n).take (a.length + e - 1), (F r n).drop (a.length + e - 1 + 3), ?_⟩
                    have h3 : ((F r n).drop (a.length + e - 1)).take 3 = [r + 1, 0, r + 1] := by
                      apply List.ext_getElem?; intro j
                      by_cases hj3 : j < 3
                      · rw [List.getElem?_take_of_lt hj3, List.getElem?_drop]
                        have h' := hr10r1_at j hj3
                        rw [List.getElem?_append_left (by omega)] at h'; exact h'
                      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
                    calc _ = (F r n).take (a.length + e - 1) ++ ((F r n).drop (a.length + e - 1)).take 3 ++ _ := by rw [h3]
                      _ = (F r n).take (a.length + e - 1 + 3) ++ _ := by rw [List.take_add]
                      _ = F r n := List.take_append_drop _ _
                  · -- Crosses boundary: a.length + e - 1 < |F r n| and a.length + e + 1 ≥ |F r n|
                    -- Since F r n ends in [0, 0] (indices |F r n| - 2 and |F r n| - 1 are BOTH 0!),
                    -- neither (a.length + e - 1) nor (a.length + e + 1) can be r + 1!
                    have hFn_last1 : (F r n ++ ((R r).map (tau r) ++ [0] ++ (((R r).map (tau r)).take e).dropLast))[(F r n).length - 1]? = some 0 := by
                      rw [List.getElem?_append_left (by unfold F; simp)]
                      unfold F; rw [List.getElem?_append_right (by simp)]
                      have : ([0, 0] ++ M r n ++ [0, 0]).length - 1 - ([0, 0] ++ M r n).length = 1 := by simp
                      rw [this]; rfl
                    have hFn_last2 : (F r n ++ ((R r).map (tau r) ++ [0] ++ (((R r).map (tau r)).take e).dropLast))[(F r n).length - 2]? = some 0 := by
                      rw [List.getElem?_append_left (by unfold F; simp)]
                      unfold F; rw [List.getElem?_append_right (by simp)]
                      have : ([0, 0] ++ M r n ++ [0, 0]).length - 2 - ([0, 0] ++ M r n).length = 0 := by simp
                      rw [this]; rfl
                    rcases (show a.length + e - 1 = (F r n).length - 1 ∨
                        a.length + e - 1 = (F r n).length - 2 by omega) with heq1 | heq2
                    · have h := hr10r1_at 0 (by omega); rw [Nat.add_zero, heq1, hFn_last1] at h; simp at h
                    · have h := hr10r1_at 0 (by omega); rw [Nat.add_zero, heq2, hFn_last2] at h; simp at h
                -- Now a.length + e ≥ (F r n).length + 1, so index a.length + e lies in ((R r).map (tau r) ++ [0] ++ ...)!
                -- Its ONLY 0 is at offset (R r).length!
                rw [List.getElem?_append_right (by omega)] at h0_pos
                have hoff_eq : a.length + e - (F r n).length = (R r).length := by
                  by_contra hne_off
                  rcases lt_or_gt_of_ne hne_off with hlt | hgt
                  · rw [List.getElem?_append_left (by simp; omega),
                        List.getElem?_append_left (by simp; omega)] at h0_pos
                    exact hR_no0 (List.mem_of_getElem? h0_pos)
                  · rw [List.getElem?_append_right (by simp; omega)] at h0_pos
                    exact hR_no0 (List.mem_of_mem_take (List.mem_of_mem_dropLast (List.mem_of_getElem? h0_pos)))
                have hlen := congrArg List.length hab
                simp only [u, List.length_append, List.length_reverse, hlen_te, List.length_cons,
                    List.length_nil, List.length_dropLast, List.length_map] at hlen
                omega
            have hnot_mid : ¬ (mid <:+: (F r n ++ mid).dropLast) := by
              have hc := hcenter mid.length (by rw [hmid_eq]; simp; have := R_length_ge_sixteen hr; omega) (le_refl _)
              dsimp only at hc
              have hu_eq : ((((R r).map (tau r)).take (mid.length - ((R r).length + 1))).reverse ++ [0] ++
                  ((R r).map (tau r)).take (mid.length - ((R r).length + 1))) = mid := by
                rw [hmid_eq]; simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]
                rw [show (R r).length + 1 + (R r).length - ((R r).length + 1) = (R r).length by omega]
                have htk : ((R r).map (tau r)).take (R r).length = (R r).map (tau r) := by
                  rw [List.take_of_length_le (by simp)]
                rw [htk, hR_pal]
              rw [hu_eq, List.take_length] at hc
              exact hc.2.2.2
            refine ⟨?_, hnot_mid⟩
            rw [isRich_iff_hasUniPalSuffix]
            have hbase := (isRich_iff_hasUniPalSuffix _).mp ih
            intro m hm1 hmle
            by_cases hle0 : m ≤ (F r n).length
            · rw [List.take_append_of_le_length hle0]; exact hbase m hm1 hle0
            · set t := m - (F r n).length
              have ht1 : 1 ≤ t := by omega
              have htle : t ≤ mid.length := by simp at hmle; omega
              rw [List.take_append, List.take_of_length_le (by omega)]
              by_cases ht_lcp : t ≤ (R r).length + 1
              · apply hreflect hn1 t ht1 htle
                have htake_sub : mid.take t = ((R r).map (tau r) ++ [0]).take t := by
                  rw [hmid_eq, List.take_append_of_le_length (by simp; omega)]
                rw [htake_sub, hprev_eq]
                have hsuf1 : (((R r).map (tau r) ++ [0]).take t).reverse <:+ [0] ++ (R r).map (tau r) := by
                  have hrev_eq : ((R r).map (tau r) ++ [0]).reverse = [0] ++ (R r).map (tau r) := by
                    rw [List.reverse_append, hR_pal]; rfl
                  rcases List.take_prefix t ((R r).map (tau r) ++ [0]) with ⟨s, hs⟩
                  refine ⟨s.reverse, ?_⟩
                  have h := congrArg List.reverse hs
                  rw [List.reverse_append, hrev_eq] at h
                  exact h
                rcases hsuf1 with ⟨s, hs⟩
                have hF_ends0 : F r (n - 1) = ([0, 0] ++ M r (n - 1) ++ [0]) ++ [0] := by
                  unfold F; simp [List.append_assoc]
                refine ⟨([0, 0] ++ M r (n - 1) ++ [0]) ++ s, ?_⟩
                rw [hF_ends0]
                have : ([0, 0] ++ M r (n - 1) ++ [0]) ++ (s ++ (((R r).map (tau r) ++ [0]).take t).reverse) =
                    ([0, 0] ++ M r (n - 1) ++ [0]) ++ ([0] ++ (R r).map (tau r)) := by rw [hs]
                simpa [List.append_assoc] using this
              · exact ⟨_, hcenter t (by omega) htle⟩
          · -- (D) n - k = 2 * r + 1 = k (i.e. n = 2*k): mid = Q_{k-1} ++ [0, 0] ++ Q_{k-1}
            by_cases hD : n - k = k
            · have hmid_eq : mid = (Ptop r).map (tau r) ++ [0, 0] ++ (Ptop r).map (tau r) := by
                show (M r (n - k)).map (tau r) = _
                rw [hD, show k = 2 * r + 1 by rfl, M_eq_k]
                simp [Ptop2, List.map_append, tau_zero]
              have hprev_eq : (M r (n - 1 - k)).map (tau r) = (Ptop r).map (tau r) := by
                rw [show n - 1 - k = 2 * r by omega, M_lt_k (by omega), Pext_top]
              have hQ_pal : IsPal ((Ptop r).map (tau r)) := by
                unfold IsPal; rw [← List.map_reverse, Ptop_isPal hr]
              have hQ_no00 : ¬ ([0, 0] <:+: (Ptop r).map (tau r)) := by
                rintro ⟨s, t, hst⟩
                have h1 := congrArg (List.map (tau r)) hst
                simp only [List.map_append, List.map_cons, List.map_nil, tau_zero, map_tau_invol] at h1
                have := Pext_no_zero_zero (j := 2 * r) hr; rw [Pext_top] at this
                exact this ⟨s.map (tau r), t.map (tau r), h1⟩
              have hQ_len_pos : 0 < ((Ptop r).map (tau r)).length := by
                simp; have := Pext_length_pos (j := 2 * r) hr; rwa [Pext_top] at this
              have hQ_first : ((Ptop r).map (tau r))[0]'hQ_len_pos = r + 1 := by
                have h0 : (Ptop r)[0]'(by simpa using hQ_len_pos) = 1 := by
                  have := Pext_getElem_zero (j := 2 * r) hr; simpa [Pext_top] using this
                simp [h0, tau]; split_ifs <;> omega
              -- [r + 1, 0, 0, r + 1] does NOT occur in F r (2*k)!
              have hno_r100r1 : ¬ ([r + 1, 0, 0, r + 1] <:+: F r n) := by
                rintro ⟨s, t, hst⟩
                have hFn_rb : F r n = renderBlocks r (expandWord k hk (sigmaIter k hk k [.A])) ++ [0, 0] := by
                  rw [← piWord_eq_renderBlocks, piWord_sigmaIter_A_F r k, show k + k = n by omega]
                rw [hFn_rb] at hst
                set bs := expandWord k hk (sigmaIter k hk k [.A])
                have h00_at : (renderBlocks r bs ++ [0, 0])[s.length + 1]? = some 0 ∧
                    (renderBlocks r bs ++ [0, 0])[s.length + 2]? = some 0 := by
                  constructor
                  · rw [← hst, List.append_assoc, List.getElem?_append_right (by omega),
                        show s.length + 1 - s.length = 1 by omega]; rfl
                  · rw [← hst, List.append_assoc, List.getElem?_append_right (by omega),
                        show s.length + 2 - s.length = 2 by omega]; rfl
                rcases (renderBlocks_zero_zero_iff hr bs (s.length + 1)).mp h00_at with ⟨idx, hidx_le, hpos⟩
                -- Neither idx = 0 (needs s.length + 1 = 0) nor idx = bs.length (needs letter after [0, 0])!
                have hidx_pos : 0 < idx := by
                  by_contra h0; have : idx = 0 := by omega
                  rw [this, blockPos_zero] at hpos; omega
                have hidx_lt : idx < bs.length := by
                  by_contra hge
                  have heq : idx = bs.length := by omega
                  rw [heq, blockPos_last] at hpos
                  have hlen := congrArg List.length hst
                  simp only [List.length_append, List.length_cons, List.length_nil] at hlen
                  omega
                -- Both bs[idx - 1] and bs[idx] must have .1 = true (since letter before is r + 1 and letter after is r + 1)!
                have hnext_eq : (renderBlocks r bs ++ [0, 0])[s.length + 3]? = some (r + 1) := by
                  rw [← hst, List.append_assoc, List.getElem?_append_right (by omega),
                      show s.length + 3 - s.length = 3 by omega]; rfl
                have hprev_eq : (renderBlocks r bs ++ [0, 0])[s.length]? = some (r + 1) := by
                  rw [← hst, List.append_assoc, List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
                have hb_next : (bs[idx]'hidx_lt).1 = true := by
                  have hget : (renderBlocks r bs ++ [0, 0])[blockPos r bs idx + 2]? =
                      some ((blockWord r (bs[idx]'hidx_lt))[0]'(blockWord_length_pos hr _)) := by
                    have hsp : renderBlocks r bs = renderBlocks r (bs.take idx) ++
                        ([0, 0] ++ blockWord r (bs[idx]'hidx_lt)) ++ renderBlocks r (bs.drop (idx + 1)) := by
                      have h1 : bs = bs.take idx ++ [bs[idx]'hidx_lt] ++ bs.drop (idx + 1) := by
                        rw [← List.take_succ_eq_append_getElem hidx_lt, List.take_append_drop]
                      conv_lhs => rw [h1, renderBlocks_append, renderBlocks_append, renderBlocks_cons, renderBlocks_nil]
                      simp [List.append_assoc]
                    rw [hsp]
                    simp only [List.append_assoc]
                    rw [List.getElem?_append_right (by unfold blockPos; omega)]
                    have hsub : blockPos r bs idx + 2 - (renderBlocks r (bs.take idx)).length = 2 := by
                      unfold blockPos; omega
                    rw [hsub]
                    simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ, List.getElem?_cons_zero]
                    rw [List.getElem?_append_left (blockWord_length_pos hr _), List.getElem?_eq_getElem]
                  rw [show s.length + 3 = blockPos r bs idx + 2 by omega, hget, blockWord_getElem_zero hr] at hnext_eq
                  cases h1 : (bs[idx]'hidx_lt).1 with
                  | true => rfl
                  | false => simp [h1] at hnext_eq; omega
                have hb_prev : (bs[idx - 1]'(by omega)).1 = true := by
                  have hlt1 : idx - 1 < bs.length := by omega
                  have hget : (renderBlocks r bs ++ [0, 0])[blockPos r bs idx - 1]? =
                      some ((blockWord r (bs[idx - 1]'hlt1))[(blockWord r (bs[idx - 1]'hlt1)).length - 1]'(by
                        have := blockWord_length_pos hr (bs[idx - 1]'hlt1); omega)) := by
                    have hsp : renderBlocks r bs = renderBlocks r (bs.take (idx - 1)) ++
                        ([0, 0] ++ blockWord r (bs[idx - 1]'hlt1)) ++ renderBlocks r (bs.drop idx) := by
                      have h1 : bs = bs.take (idx - 1) ++ [bs[idx - 1]'hlt1] ++ bs.drop idx := by
                        have h := List.take_append_drop ((idx - 1) + 1) bs
                        rw [List.take_succ_eq_append_getElem hlt1, show idx - 1 + 1 = idx by omega] at h
                        exact h.symm
                      conv_lhs => rw [h1, renderBlocks_append, renderBlocks_append, renderBlocks_cons, renderBlocks_nil]
                      simp [List.append_assoc]
                    have hbp_succ : blockPos r bs idx = (renderBlocks r (bs.take (idx - 1))).length + 2 + (blockWord r (bs[idx - 1]'hlt1)).length := by
                      have h := blockPos_succ r hlt1
                      rw [show idx - 1 + 1 = idx by omega] at h; unfold blockPos at h; exact h
                    rw [hsp]; simp only [List.append_assoc]
                    rw [List.getElem?_append_right (by have := blockWord_length_pos hr (bs[idx - 1]'hlt1); omega)]
                    have hsub : blockPos r bs idx - 1 - (renderBlocks r (bs.take (idx - 1))).length =
                        2 + ((blockWord r (bs[idx - 1]'hlt1)).length - 1) := by
                      have := blockWord_length_pos hr (bs[idx - 1]'hlt1); omega
                    rw [hsub]
                    simp only [List.cons_append, List.nil_append]
                    have hstep2 : ∀ (l : List ℕ) (a b : ℕ) (m : ℕ), (a :: b :: l)[2 + m]? = l[m]? := by
                      intro l a b m; rw [Nat.add_comm]; rfl
                    rw [hstep2, List.getElem?_append_left (by have := blockWord_length_pos hr (bs[idx - 1]'hlt1); omega),
                        List.getElem?_eq_getElem]
                  rw [show s.length = blockPos r bs idx - 1 by omega, hget] at hprev_eq
                  have hlast_eq : (blockWord r (bs[idx - 1]'hlt1))[(blockWord r (bs[idx - 1]'hlt1)).length - 1]'(by
                      have := blockWord_length_pos hr (bs[idx - 1]'hlt1); omega) =
                      (blockWord r (bs[idx - 1]'hlt1))[0]'(blockWord_length_pos hr _) := by
                    apply getElem_of_getElem?_eq_some
                    have hpal_b : IsPal (blockWord r (bs[idx - 1]'hlt1)) := by
                      unfold blockWord; split_ifs
                      · unfold IsPal; rw [← List.map_reverse, Pext_isPal hr]
                      · exact Pext_isPal hr
                    have hsym := pal_getElem?_symm hpal_b (blockWord_length_pos hr (bs[idx - 1]'hlt1))
                    simp only [Nat.sub_zero] at hsym
                    rw [← hsym, List.getElem?_eq_getElem (blockWord_length_pos hr _)]
                  rw [hlast_eq, blockWord_getElem_zero hr] at hprev_eq
                  cases h1 : (bs[idx - 1]'hlt1).1 with
                  | true => rfl
                  | false => simp [h1] at hprev_eq; omega
                -- Impossible: in expandWord (Z k), B ∉ Z k, and every beta is flanked by A (false)!
                set zk := sigmaIter k hk k [.A]
                have hbs_eq : bs = expandWord k hk zk := rfl
                have hzk_valid : ValidZ k hk zk := validZ_sigmaIter k (validZ_A k hk)
                have hnoB : Sym.B ∉ zk := fun h => by
                  have := (sigmaIter_A_mem_bounds k hk k).2.1 h; omega
                rcases expandWord_locate zk (show idx - 1 < (expandWord k hk zk).length by rw [← hbs_eq]; omega) with
                  ⟨p, hp, d, hd, hpos_p, hg_p⟩
                rw [← hbs_eq, List.getElem?_eq_getElem (by omega)] at hg_p
                have heq_p := Option.some.inj hg_p
                cases hzp : zk[p]'hp with
                | A =>
                  simp only [hzp, expandSym, List.length_cons, List.length_nil] at hd heq_p
                  rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl <;> (rw [heq_p] at hb_prev; simp at hb_prev)
                | alpha i =>
                  simp only [hzp, expandSym, List.length_cons, List.length_nil] at hd heq_p
                  have hd0 : d = 0 := by omega
                  subst hd0; rw [heq_p] at hb_prev; simp at hb_prev
                | B => exact hnoB (hzp ▸ List.getElem_mem hp)
                | beta i =>
                  simp only [hzp, expandSym, List.length_cons, List.length_nil] at hd
                  have hd0 : d = 0 := by omega
                  subst hd0
                  have hfl := (hzk_valid.beta_flank p i (by rw [List.getElem?_eq_getElem hp, hzp])).2.2
                  have hp1 : p + 1 < zk.length := by
                    by_contra hge; rw [List.getElem?_eq_none (by omega)] at hfl; simp at hfl
                  have hzp1 : zk[p + 1]'hp1 = .A := getElem_of_getElem?_eq_some hp1 hfl
                  have hidx_pos' : idx = (expandWord k hk (zk.take (p + 1))).length + 0 := by
                    rw [List.take_succ_eq_append_getElem hp, expandWord_append, List.length_append]
                    have hlen1 : (expandWord k hk [zk[p]'hp]).length = 1 := by
                      simp [expandWord, hzp, expandSym]
                    rw [hlen1]; omega
                  have hg_next : (expandWord k hk zk)[(expandWord k hk (zk.take (p + 1))).length + 0]? =
                      some ((expandSym k hk (zk[p + 1]'hp1))[0]'(by rw [hzp1]; simp [expandSym])) :=
                    flatMap_getElem?_at (expandSym k hk) zk hp1 (d := 0) (by rw [hzp1]; simp [expandSym])
                  rw [← hidx_pos', ← hbs_eq, List.getElem?_eq_getElem hidx_lt] at hg_next
                  have heq_n := Option.some.inj hg_next
                  rw [heq_n] at hb_next
                  simp [hzp1, expandSym] at hb_next
              have hcenter : ∀ t, (Ptop r).length + 2 < t → t ≤ mid.length →
                  let e := t - ((Ptop r).length + 2)
                  let u := (((Ptop r).map (tau r)).take e).reverse ++ [0, 0] ++ ((Ptop r).map (tau r)).take e
                  u ≠ [] ∧ IsPal u ∧ u <:+ F r n ++ mid.take t ∧ ¬ (u <:+: (F r n ++ mid.take t).dropLast) := by
                intro t ht_gt htle
                set e := t - ((Ptop r).length + 2)
                have he1 : 1 ≤ e := by omega
                have hele : e ≤ (Ptop r).length := by rw [hmid_eq] at htle; simp at htle; omega
                let u := (((Ptop r).map (tau r)).take e).reverse ++ [0, 0] ++ ((Ptop r).map (tau r)).take e
                refine ⟨by simp [u], ?_, ?_, ?_⟩
                · simpa [u, List.append_assoc, List.reverse_reverse] using
                    isPal_append_reverse (((Ptop r).map (tau r)).take e).reverse [0, 0] rfl
                · have htake_mid : mid.take t = (Ptop r).map (tau r) ++ [0, 0] ++ ((Ptop r).map (tau r)).take e := by
                    rw [hmid_eq, List.take_append, List.take_of_length_le (by simp; omega)]
                    simp [e, List.length_append]
                  rw [htake_mid]
                  refine ⟨F r n ++ ((Ptop r).map (tau r)).take ((Ptop r).length - e), ?_⟩
                  have hrev : (((Ptop r).map (tau r)).take e).reverse = ((Ptop r).map (tau r)).drop ((Ptop r).length - e) := by
                    have h1 : (((Ptop r).map (tau r)).take e).reverse =
                        (((Ptop r).map (tau r)).reverse.take e).reverse := by rw [hQ_pal]
                    rw [h1, List.reverse_take, List.reverse_reverse, List.length_reverse, List.length_map]
                  simp only [u, hrev, ← List.append_assoc]
                  rw [List.append_assoc (F r n), List.take_append_drop]
                · rintro ⟨a, b, hab⟩
                  have hne_t : mid.take t ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
                  rw [List.dropLast_append_of_ne_nil hne_t] at hab
                  have htake_dl : (mid.take t).dropLast = (Ptop r).map (tau r) ++ [0, 0] ++ (((Ptop r).map (tau r)).take e).dropLast := by
                    have htake_mid : mid.take t = (Ptop r).map (tau r) ++ [0, 0] ++ ((Ptop r).map (tau r)).take e := by
                      rw [hmid_eq, List.take_append, List.take_of_length_le (by simp; omega)]
                      simp [e, List.length_append]
                    rw [htake_mid, List.dropLast_append_of_ne_nil (List.ne_nil_of_length_pos (by simp; omega))]
                  rw [htake_dl] at hab
                  have hlen_te : (((Ptop r).map (tau r)).take e).length = e := by simp [hele]
                  have hr100r1_at : ∀ off, off < 4 →
                      (F r n ++ ((Ptop r).map (tau r) ++ [0, 0] ++ (((Ptop r).map (tau r)).take e).dropLast))[a.length + e - 1 + off]? =
                        ([r + 1, 0, 0, r + 1] : List ℕ)[off]? := by
                    intro off hoff
                    rw [← hab, List.append_assoc, List.getElem?_append_right (by omega),
                        show a.length + e - 1 + off - a.length = e - 1 + off by omega,
                        List.getElem?_append_left (by simp [u, hlen_te]; omega)]
                    rcases (show off = 0 ∨ off = 1 ∨ off = 2 ∨ off = 3 by omega) with rfl | rfl | rfl | rfl
                    · rw [Nat.add_zero, List.append_assoc, List.getElem?_append_left (by simp [hlen_te]; omega),
                          List.getElem?_eq_getElem (by simp [hlen_te]; omega), List.getElem_reverse]
                      simp [hlen_te, hQ_first]
                    · rw [show e - 1 + 1 = e by omega, List.append_assoc,
                          List.getElem?_append_right (by simp [hlen_te]), List.length_reverse, hlen_te, Nat.sub_self]
                      rfl
                    · rw [show e - 1 + 2 = e + 1 by omega, List.append_assoc,
                          List.getElem?_append_right (by simp [hlen_te]), List.length_reverse, hlen_te,
                          show e + 1 - e = 1 by omega]
                      rfl
                    · rw [show e - 1 + 3 = e + 2 by omega, List.append_assoc,
                          List.getElem?_append_right (by simp [hlen_te]), List.length_reverse, hlen_te,
                          show e + 2 - e = 2 by omega]
                      change (((Ptop r).map (tau r)).take e)[0]? = some (r + 1)
                      rw [List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem hQ_len_pos, hQ_first]
                  have hpos_ge : (F r n).length ≤ a.length + e - 1 := by
                    by_contra hlt
                    by_cases hle : a.length + e + 3 ≤ (F r n).length
                    · apply hno_r100r1
                      refine ⟨(F r n).take (a.length + e - 1), (F r n).drop (a.length + e - 1 + 4), ?_⟩
                      have h4 : ((F r n).drop (a.length + e - 1)).take 4 = [r + 1, 0, 0, r + 1] := by
                        apply List.ext_getElem?; intro j
                        by_cases hj4 : j < 4
                        · rw [List.getElem?_take_of_lt hj4, List.getElem?_drop]
                          have h' := hr100r1_at j hj4
                          rw [List.getElem?_append_left (by omega)] at h'; exact h'
                        · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
                      calc _ = (F r n).take (a.length + e - 1) ++ ((F r n).drop (a.length + e - 1)).take 4 ++ _ := by rw [h4]
                        _ = (F r n).take (a.length + e - 1 + 4) ++ _ := by rw [List.take_add]
                        _ = F r n := List.take_append_drop _ _
                    · -- Crosses boundary of F r n: indices |F r n| - 3, -2, -1 are 1, 0, 0!
                      have hFn_1 : (F r n ++ ((Ptop r).map (tau r) ++ [0, 0] ++ (((Ptop r).map (tau r)).take e).dropLast))[(F r n).length - 1]? = some 0 := by
                        rw [List.getElem?_append_left (by unfold F; simp)]
                        unfold F; rw [List.getElem?_append_right (by simp)]
                        have : ([0, 0] ++ M r n ++ [0, 0]).length - 1 - ([0, 0] ++ M r n).length = 1 := by simp
                        rw [this]; rfl
                      have hFn_2 : (F r n ++ ((Ptop r).map (tau r) ++ [0, 0] ++ (((Ptop r).map (tau r)).take e).dropLast))[(F r n).length - 2]? = some 0 := by
                        rw [List.getElem?_append_left (by unfold F; simp)]
                        unfold F; rw [List.getElem?_append_right (by simp)]
                        have : ([0, 0] ++ M r n ++ [0, 0]).length - 2 - ([0, 0] ++ M r n).length = 0 := by simp
                        rw [this]; rfl
                      have hFn_3 : (F r n ++ ((Ptop r).map (tau r) ++ [0, 0] ++ (((Ptop r).map (tau r)).take e).dropLast))[(F r n).length - 3]? = some 1 := by
                        rw [List.getElem?_append_left (by unfold F; simp)]
                        unfold F
                        rw [List.getElem?_append_left (by simp),
                            List.getElem?_append_right (by simp; have := M_length_pos hr n; omega)]
                        have hsub : ([0, 0] ++ M r n ++ [0, 0]).length - 3 - ([0, 0] : List ℕ).length = (M r n).length - 1 := by
                          simp
                        rw [hsub, List.getElem?_eq_getElem (by have := M_length_pos hr n; omega), M_getElem_last hr n]
                      rcases (show a.length + e - 1 = (F r n).length - 1 ∨
                          a.length + e - 1 = (F r n).length - 2 ∨
                          a.length + e - 1 = (F r n).length - 3 by omega) with heq1 | heq2 | heq3
                      · have h := hr100r1_at 0 (by omega); rw [Nat.add_zero, heq1, hFn_1] at h; simp at h
                      · have h := hr100r1_at 0 (by omega); rw [Nat.add_zero, heq2, hFn_2] at h; simp at h
                      · have h := hr100r1_at 0 (by omega); rw [Nat.add_zero, heq3, hFn_3] at h; simp at h; omega
                  -- So [r+1, 0, 0, r+1] starts inside (Ptop r).map (tau r) ++ [0, 0] ++ ...!
                  -- Its [0, 0] at a.length + e MUST be the unique [0, 0] at offset (Ptop r).length!
                  have h00_0 := hr100r1_at 1 (by omega)
                  have h00_1 := hr100r1_at 2 (by omega)
                  rw [show a.length + e - 1 + 1 = a.length + e by omega, List.getElem?_append_right (by omega)] at h00_0
                  rw [show a.length + e - 1 + 2 = a.length + e + 1 by omega, List.getElem?_append_right (by omega)] at h00_1
                  have hoff_eq : a.length + e - (F r n).length = (Ptop r).length := by
                    by_contra hne_off
                    rcases lt_or_gt_of_ne hne_off with hlt | hgt
                    · by_cases hlt1 : a.length + e - (F r n).length + 1 < (Ptop r).length
                      · apply hQ_no00
                        set off := a.length + e - (F r n).length
                        have hp0 : ((Ptop r).map (tau r))[off]? = some 0 := by
                          rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega)] at h00_0
                          exact h00_0
                        have hp1 : ((Ptop r).map (tau r))[off + 1]? = some 0 := by
                          rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega)] at h00_1
                          simpa [show a.length + e + 1 - (F r n).length = off + 1 by omega] using h00_1
                        refine ⟨((Ptop r).map (tau r)).take off, ((Ptop r).map (tau r)).drop (off + 2), ?_⟩
                        have h2 : (((Ptop r).map (tau r)).drop off).take 2 = [0, 0] := by
                          apply List.ext_getElem?; intro j
                          rcases (show j = 0 ∨ j = 1 ∨ 2 ≤ j by omega) with rfl | rfl | hge
                          · simpa [List.getElem?_take, List.getElem?_drop] using hp0
                          · simpa [List.getElem?_take, List.getElem?_drop] using hp1
                          · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
                        calc _ = _ ++ (((Ptop r).map (tau r)).drop off).take 2 ++ _ := by rw [h2]
                          _ = ((Ptop r).map (tau r)).take (off + 2) ++ _ := by rw [List.take_add]
                          _ = _ := List.take_append_drop _ _
                      · -- off = (Ptop r).length - 1: last letter of (Ptop r).map (tau r) is r + 1 ≠ 0!
                        rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega)] at h00_0
                        have hsym := pal_getElem?_symm hQ_pal hQ_len_pos
                        simp only [Nat.sub_zero, List.length_map] at hsym
                        rw [show a.length + e - (F r n).length = (Ptop r).length - 1 by omega, ← hsym,
                            List.getElem?_eq_getElem hQ_len_pos, hQ_first] at h00_0
                        simp at h00_0
                    · by_cases heq1 : a.length + e - (F r n).length = (Ptop r).length + 1
                      · -- Next letter at off + 1 is first letter of (((Ptop r).map (tau r)).take e).dropLast = r + 1 ≠ 0!
                        rw [List.getElem?_append_right (by simp; omega)] at h00_1
                        have hsub : a.length + e + 1 - (F r n).length - ((Ptop r).map (tau r) ++ [0, 0]).length = 0 := by
                          simp; omega
                        rw [hsub] at h00_1
                        have hlt_dl : 0 < ((((Ptop r).map (tau r)).take e).dropLast).length := by
                          by_contra h0; rw [List.getElem?_eq_none (by omega)] at h00_1; simp at h00_1
                        rw [List.getElem?_eq_getElem hlt_dl, List.getElem_dropLast hlt_dl, List.getElem_take, hQ_first] at h00_1
                        simp at h00_1
                      · -- [0, 0] inside (((Ptop r).map (tau r)).take e).dropLast, impossible by hQ_no00!
                        apply hQ_no00
                        set off := a.length + e - (F r n).length - ((Ptop r).length + 2)
                        have hp0 : ((((Ptop r).map (tau r)).take e).dropLast)[off]? = some 0 := by
                          rw [List.getElem?_append_right (by simp; omega)] at h00_0
                          simpa [off, List.length_append] using h00_0
                        have hp1 : ((((Ptop r).map (tau r)).take e).dropLast)[off + 1]? = some 0 := by
                          rw [List.getElem?_append_right (by simp; omega)] at h00_1
                          simpa [off, List.length_append, show a.length + e + 1 - (F r n).length - ((Ptop r).length + 2) = off + 1 by omega] using h00_1
                        have hinf_dl : [0, 0] <:+: (((Ptop r).map (tau r)).take e).dropLast := by
                          refine ⟨((((Ptop r).map (tau r)).take e).dropLast).take off,
                              ((((Ptop r).map (tau r)).take e).dropLast).drop (off + 2), ?_⟩
                          have h2 : (((((Ptop r).map (tau r)).take e).dropLast).drop off).take 2 = [0, 0] := by
                            apply List.ext_getElem?; intro j
                            rcases (show j = 0 ∨ j = 1 ∨ 2 ≤ j by omega) with rfl | rfl | hge
                            · simpa [List.getElem?_take, List.getElem?_drop] using hp0
                            · simpa [List.getElem?_take, List.getElem?_drop] using hp1
                            · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
                          calc _ = _ ++ (((((Ptop r).map (tau r)).take e).dropLast).drop off).take 2 ++ _ := by rw [h2]
                            _ = ((((Ptop r).map (tau r)).take e).dropLast).take (off + 2) ++ _ := by rw [List.take_add]
                            _ = _ := List.take_append_drop _ _
                        exact hinf_dl.trans ((List.dropLast_prefix _).trans (List.take_prefix _ _)).isInfix
                  have hlen := congrArg List.length hab
                  simp only [u, List.length_append, List.length_reverse, hlen_te, List.length_cons,
                      List.length_nil, List.length_dropLast, List.length_map] at hlen
                  omega
              have hnot_mid : ¬ (mid <:+: (F r n ++ mid).dropLast) := by
                have hc := hcenter mid.length (by rw [hmid_eq]; simp; have := hQ_len_pos; simp at this; omega) (le_refl _)
                dsimp only at hc
                have hu_eq : ((((Ptop r).map (tau r)).take (mid.length - ((Ptop r).length + 2))).reverse ++ [0, 0] ++
                    ((Ptop r).map (tau r)).take (mid.length - ((Ptop r).length + 2))) = mid := by
                  rw [hmid_eq]; simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]
                  rw [show (Ptop r).length + 2 + (Ptop r).length - ((Ptop r).length + 2) = (Ptop r).length by omega]
                  have htk : ((Ptop r).map (tau r)).take (Ptop r).length = (Ptop r).map (tau r) := by
                    rw [List.take_of_length_le (by simp)]
                  rw [htk, hQ_pal]
                rw [hu_eq, List.take_length] at hc
                exact hc.2.2.2
              refine ⟨?_, hnot_mid⟩
              rw [isRich_iff_hasUniPalSuffix]
              have hbase := (isRich_iff_hasUniPalSuffix _).mp ih
              intro m hm1 hmle
              by_cases hle0 : m ≤ (F r n).length
              · rw [List.take_append_of_le_length hle0]; exact hbase m hm1 hle0
              · set t := m - (F r n).length
                have ht1 : 1 ≤ t := by omega
                have htle : t ≤ mid.length := by simp at hmle; omega
                rw [List.take_append, List.take_of_length_le (by omega)]
                by_cases ht_lcp : t ≤ (Ptop r).length + 2
                · apply hreflect hn1 t ht1 htle
                  have htake_sub : mid.take t = ((Ptop r).map (tau r) ++ [0, 0]).take t := by
                    rw [hmid_eq, List.take_append_of_le_length (by simp; omega)]
                  rw [htake_sub, hprev_eq]
                  have hsuf1 : (((Ptop r).map (tau r) ++ [0, 0]).take t).reverse <:+ [0, 0] ++ (Ptop r).map (tau r) := by
                    have hrev_eq : ((Ptop r).map (tau r) ++ [0, 0]).reverse = [0, 0] ++ (Ptop r).map (tau r) := by
                      rw [List.reverse_append, hQ_pal]; rfl
                    rcases List.take_prefix t ((Ptop r).map (tau r) ++ [0, 0]) with ⟨s, hs⟩
                    refine ⟨s.reverse, ?_⟩
                    have h := congrArg List.reverse hs
                    rw [List.reverse_append, hrev_eq] at h
                    exact h
                  rcases hsuf1 with ⟨s, hs⟩
                  refine ⟨([0, 0] ++ M r (n - 1)) ++ s, ?_⟩
                  have : ([0, 0] ++ M r (n - 1)) ++ (s ++ (((Ptop r).map (tau r) ++ [0, 0]).take t).reverse) =
                      ([0, 0] ++ M r (n - 1)) ++ ([0, 0] ++ (Ptop r).map (tau r)) := by rw [hs]
                  simpa [F, List.append_assoc] using this
                · exact ⟨_, hcenter t (by omega) htle⟩
            · exact F_isRich_step_E hr (by omega) ih

/-- **Lemma 3 (Main):** For every `r ≥ 2`, the infinite `(2r + 1)`-ary word `w_odd r` is rich! -/
theorem w_odd_isInfRich {r : ℕ} (hr : 2 ≤ r) : IsInfRich (w_odd r) := by
  intro i m
  exact (F_isRich hr (2 * r + 1 + (i + m))).of_infix (factor_w_odd_infix_F hr i m)

end RichWordsOddDisproof
