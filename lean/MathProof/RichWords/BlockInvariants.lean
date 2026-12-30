module

public import MathProof.RichWords.SigmaMorph
import Mathlib.Tactic

@[expose] public section

/-!
# `00`-Block Parsing, `ValidZ` Invariants, and Structural Morphism Properties

Develops `ElemBlock`, `blockWord`, `renderBlocks`, `blockPos`, `expandSym`,
`expandWord`, `ValidZ`, `symPos`, Facts L1/L2, and structural invariants of `σ_k^t(A)`.
-/

namespace RichWordsOddDisproof

/-! ## Section 5: `00`-Block Parsing, `ValidZ` Invariants, and Lemma 2 Desubstitution -/

/-- Elementary `00`-delimited block: `(false, j)` for `Pext r j`, `(true, j)` for `τ(Pext r j)`. -/
abbrev ElemBlock (k : ℕ) := Bool × Fin k

def blockWord (r : ℕ) (b : ElemBlock (2 * r + 1)) : List ℕ :=
  if b.1 then (Pext r b.2.val).map (tau r) else Pext r b.2.val

def renderBlocks (r : ℕ) (bs : List (ElemBlock (2 * r + 1))) : List ℕ :=
  bs.flatMap (fun b => [0, 0] ++ blockWord r b)

def blockPos (r : ℕ) (bs : List (ElemBlock (2 * r + 1))) (t : ℕ) : ℕ :=
  (renderBlocks r (bs.take t)).length

lemma renderBlocks_nil (r : ℕ) : renderBlocks r [] = [] := rfl

lemma renderBlocks_cons (r : ℕ) (b : ElemBlock (2 * r + 1)) (bs : List (ElemBlock (2 * r + 1))) :
    renderBlocks r (b :: bs) = [0, 0] ++ blockWord r b ++ renderBlocks r bs := by
  simp [renderBlocks, List.append_assoc]

lemma renderBlocks_append (r : ℕ) (bs₁ bs₂ : List (ElemBlock (2 * r + 1))) :
    renderBlocks r (bs₁ ++ bs₂) = renderBlocks r bs₁ ++ renderBlocks r bs₂ :=
  List.flatMap_append

lemma blockWord_isPal {r : ℕ} (hr : 2 ≤ r) (b : ElemBlock (2 * r + 1)) :
    IsPal (blockWord r b) := by
  unfold blockWord
  split_ifs
  · exact isPal_map (tau r) (Pext_isPal hr)
  · exact Pext_isPal hr

lemma blockWord_length_pos {r : ℕ} (hr : 2 ≤ r) (b : ElemBlock (2 * r + 1)) :
    0 < (blockWord r b).length := by
  unfold blockWord
  split_ifs <;> simp [Pext_length_pos hr]

lemma blockWord_getElem_zero {r : ℕ} (hr : 2 ≤ r) (b : ElemBlock (2 * r + 1)) :
    (blockWord r b)[0]'(blockWord_length_pos hr b) = if b.1 then r + 1 else 1 := by
  apply getElem_of_getElem?_eq_some
  unfold blockWord
  split_ifs with h
  · rw [List.getElem?_map, List.getElem?_eq_getElem (Pext_length_pos hr), Pext_getElem_zero hr]
    simp [tau]; split_ifs <;> omega
  · rw [List.getElem?_eq_getElem (Pext_length_pos hr), Pext_getElem_zero hr]

lemma blockWord_getElem_last {r : ℕ} (hr : 2 ≤ r) (b : ElemBlock (2 * r + 1)) :
    (blockWord r b)[(blockWord r b).length - 1]'(by have := blockWord_length_pos hr b; omega) =
      if b.1 then r + 1 else 1 := by
  apply getElem_of_getElem?_eq_some
  have hsym := pal_getElem?_symm (blockWord_isPal hr b) (blockWord_length_pos hr b)
  simp only [Nat.sub_zero] at hsym
  rw [← hsym, List.getElem?_eq_getElem (blockWord_length_pos hr b), blockWord_getElem_zero hr b]

lemma blockWord_first_ne_zero {r : ℕ} (hr : 2 ≤ r) (b : ElemBlock (2 * r + 1)) :
    (blockWord r b)[0]'(blockWord_length_pos hr b) ≠ 0 := by
  rw [blockWord_getElem_zero hr b]; split_ifs <;> omega

lemma blockWord_last_ne_zero {r : ℕ} (hr : 2 ≤ r) (b : ElemBlock (2 * r + 1)) :
    (blockWord r b)[(blockWord r b).length - 1]'(by have := blockWord_length_pos hr b; omega) ≠ 0 := by
  rw [blockWord_getElem_last hr b]; split_ifs <;> omega

lemma Pext_no_zero_zero {r j : ℕ} (hr : 2 ≤ r) : ¬ ([0, 0] <:+: Pext r j) := by
  unfold Pext
  split_ifs with h
  · intro hinf
    have h0 : 0 ∈ P r j := hinf.subset (by simp)
    have := P_mem_bounds hr h h0; omega
  · rintro ⟨s, t, hst⟩
    have hget : ∀ i, (Ptop r)[i]? = some 0 → i = (R r).length := by
      intro i hi
      unfold Ptop at hi
      have hnot : ∀ m, (R r)[m]? ≠ some 0 := fun m hm =>
        zero_not_mem_R hr (List.mem_of_getElem? hm)
      by_cases h1 : i < (R r).length
      · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left h1] at hi
        exact absurd hi (hnot i)
      · by_cases h2 : i = (R r).length
        · exact h2
        · rw [List.getElem?_append_right (by simp; omega)] at hi
          exact absurd hi (hnot _)
    have g1 : (Ptop r)[s.length]? = some 0 := by
      rw [← hst, List.getElem?_append_left (by simp), List.getElem?_append_right (le_refl _)]; simp
    have g2 : (Ptop r)[s.length + 1]? = some 0 := by
      rw [← hst, List.getElem?_append_left (by simp), List.getElem?_append_right (by omega)]
      have : s.length + 1 - s.length = 1 := by omega
      simp [this]
    have e1 := hget _ g1
    have e2 := hget _ g2
    omega

lemma blockWord_no_zero_zero {r : ℕ} (hr : 2 ≤ r) (b : ElemBlock (2 * r + 1)) :
    ¬ ([0, 0] <:+: blockWord r b) := by
  unfold blockWord
  split_ifs with h
  · rintro ⟨s, t, hst⟩
    have h1 := congrArg (List.map (tau r)) hst
    simp only [List.map_append, List.map_cons, List.map_nil, tau_zero, map_tau_invol] at h1
    exact Pext_no_zero_zero hr ⟨s.map (tau r), t.map (tau r), h1⟩
  · exact Pext_no_zero_zero hr

lemma Pext_length_lt_succ {r j : ℕ} (hr : 2 ≤ r) (hj : j < 2 * r) :
    (Pext r j).length < (Pext r (j + 1)).length := by
  by_cases h1 : j + 1 < 2 * r
  · rw [Pext_lt hj, Pext_lt h1]; exact P_length_lt_succ hr h1
  · have hj_eq : j = 2 * r - 1 := by omega
    have hj1 : j + 1 = 2 * r := by omega
    rw [Pext_lt hj, hj1, hj_eq, P_last hr, Pext_top]
    unfold Ptop; simp

lemma flatMap_getElem?_at {α β : Type*} (f : α → List β) (z : List α)
    {t : ℕ} (ht : t < z.length) {d : ℕ} (hd : d < (f (z[t]'ht)).length) :
    (z.flatMap f)[((z.take t).flatMap f).length + d]? = some ((f (z[t]'ht))[d]'hd) := by
  have hsp : z.flatMap f = (z.take t).flatMap f ++ f (z[t]'ht) ++ (z.drop (t + 1)).flatMap f := by
    have h1 : z = z.take t ++ [z[t]'ht] ++ z.drop (t + 1) := by
      rw [← List.take_succ_eq_append_getElem ht, List.take_append_drop]
    have h2 := congrArg (List.flatMap f) h1
    rw [List.flatMap_append, List.flatMap_append, List.flatMap_singleton] at h2
    exact h2
  rw [hsp, List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, List.getElem?_append_left hd, List.getElem?_eq_getElem hd]

lemma Pext_length_strictMono {r : ℕ} (hr : 2 ≤ r) {i j : ℕ} (hij : i < j) (hj : j < 2 * r + 1) :
    (Pext r i).length < (Pext r j).length := by
  induction j with
  | zero => omega
  | succ m ih =>
    by_cases him : i = m
    · subst him; exact Pext_length_lt_succ hr (by omega)
    · exact (ih (by omega) (by omega)).trans (Pext_length_lt_succ hr (by omega))

lemma blockWord_injective {r : ℕ} (hr : 2 ≤ r) {b₁ b₂ : ElemBlock (2 * r + 1)}
    (h : blockWord r b₁ = blockWord r b₂) : b₁ = b₂ := by
  have hb1 : b₁.1 = b₂.1 := by
    have h0 : (blockWord r b₁)[0]? = (blockWord r b₂)[0]? := by rw [h]
    rw [List.getElem?_eq_getElem (blockWord_length_pos hr b₁),
        List.getElem?_eq_getElem (blockWord_length_pos hr b₂),
        blockWord_getElem_zero hr b₁, blockWord_getElem_zero hr b₂] at h0
    have heq := Option.some.inj h0
    cases h1 : b₁.1 <;> cases h2 : b₂.1 <;> simp [h1, h2] at heq ⊢ <;> omega
  have hlen : (Pext r b₁.2.val).length = (Pext r b₂.2.val).length := by
    have := congrArg List.length h
    unfold blockWord at this
    cases h1 : b₁.1 <;> cases h2 : b₂.1 <;> simp [h1, h2] at hb1 this ⊢ <;> exact this
  have hb2 : b₁.2 = b₂.2 := by
    apply Fin.ext
    rcases lt_trichotomy b₁.2.val b₂.2.val with hlt | heq | hgt
    · exact absurd hlen (ne_of_lt (Pext_length_strictMono hr hlt b₂.2.isLt))
    · exact heq
    · exact absurd hlen (ne_of_gt (Pext_length_strictMono hr hgt b₁.2.isLt))
  exact Prod.ext hb1 hb2

lemma blockPos_zero (r : ℕ) (bs : List (ElemBlock (2 * r + 1))) :
    blockPos r bs 0 = 0 := rfl

lemma blockPos_cons_succ (r : ℕ) (b : ElemBlock (2 * r + 1)) (bs : List (ElemBlock (2 * r + 1))) (t : ℕ) :
    blockPos r (b :: bs) (t + 1) = 2 + (blockWord r b).length + blockPos r bs t := by
  unfold blockPos
  simp only [List.take_succ_cons, renderBlocks_cons, List.length_append, List.length_cons, List.length_nil]

lemma blockPos_succ (r : ℕ) {bs : List (ElemBlock (2 * r + 1))} {t : ℕ} (ht : t < bs.length) :
    blockPos r bs (t + 1) = blockPos r bs t + 2 + (blockWord r (bs[t]'ht)).length := by
  unfold blockPos
  rw [List.take_succ_eq_append_getElem ht, renderBlocks_append, renderBlocks_cons, renderBlocks_nil,
      List.length_append, List.length_append, List.length_append]
  simp; omega

lemma blockPos_le_length (r : ℕ) (bs : List (ElemBlock (2 * r + 1))) (t : ℕ) :
    blockPos r bs t ≤ (renderBlocks r bs).length := by
  unfold blockPos
  have h : bs.take t ++ bs.drop t = bs := List.take_append_drop t bs
  have h1 := congrArg (fun x => (renderBlocks r x).length) h
  rw [renderBlocks_append, List.length_append] at h1
  omega

lemma blockPos_last (r : ℕ) (bs : List (ElemBlock (2 * r + 1))) :
    blockPos r bs bs.length = (renderBlocks r bs).length := by
  unfold blockPos; simp

lemma blockPos_strictMono {r : ℕ} (hr : 2 ≤ r) (bs : List (ElemBlock (2 * r + 1)))
    {t₁ t₂ : ℕ} (h12 : t₁ < t₂) (h2 : t₂ ≤ bs.length) :
    blockPos r bs t₁ < blockPos r bs t₂ := by
  induction bs generalizing t₁ t₂ with
  | nil => simp at h2; omega
  | cons b bs ih =>
    cases t₂ with
    | zero => omega
    | succ t₂' =>
      cases t₁ with
      | zero =>
        rw [blockPos_zero, blockPos_cons_succ]; omega
      | succ t₁' =>
        rw [blockPos_cons_succ, blockPos_cons_succ]
        have hlt := ih (t₁ := t₁') (t₂ := t₂') (by omega) (by simp at h2; omega)
        omega

/-- **Unique `00`-Boundary Characterization:** `[0, 0]` occurs at index `i` in
    `renderBlocks r bs ++ [0, 0]` if and only if `i = blockPos r bs t` for some `t ≤ bs.length`. -/
theorem renderBlocks_zero_zero_iff {r : ℕ} (hr : 2 ≤ r) (bs : List (ElemBlock (2 * r + 1))) (i : ℕ) :
    ((renderBlocks r bs ++ [0, 0])[i]? = some 0 ∧
     (renderBlocks r bs ++ [0, 0])[i + 1]? = some 0) ↔
    ∃ t ≤ bs.length, i = blockPos r bs t := by
  induction bs generalizing i with
  | nil =>
    simp only [renderBlocks_nil, List.nil_append, List.length_nil, Nat.le_zero, exists_eq_left,
      blockPos_zero]
    cases i with
    | zero => simp
    | succ i' =>
      cases i' with
      | zero => simp
      | succ i'' => simp
  | cons b bs ih =>
    rw [renderBlocks_cons]
    set L := (blockWord r b).length
    have hL : 0 < L := blockWord_length_pos hr b
    have hrew : [0, 0] ++ blockWord r b ++ renderBlocks r bs ++ [0, 0] =
        ([0, 0] ++ blockWord r b) ++ (renderBlocks r bs ++ [0, 0]) := by
      simp [List.append_assoc]
    rw [hrew]
    by_cases h0 : i = 0
    · subst h0
      simp only [List.getElem?_append_left (by simp : 0 < ([0, 0] ++ blockWord r b).length),
        List.getElem?_append_left (by simp : 1 < ([0, 0] ++ blockWord r b).length)]
      constructor
      · intro _; exact ⟨0, Nat.zero_le _, rfl⟩
      · intro _; simp
    · by_cases h1 : i = 1
      · subst h1
        have hget2 : (([0, 0] ++ blockWord r b) ++ (renderBlocks r bs ++ [0, 0]))[2]? =
            some ((blockWord r b)[0]'hL) := by
          rw [List.getElem?_append_left (by simp; omega),
              List.getElem?_append_right (by simp),
              List.getElem?_eq_getElem (by omega)]
          rfl
        rw [show 1 + 1 = 2 by rfl, hget2]
        constructor
        · rintro ⟨_, h2⟩
          exact absurd (Option.some.inj h2) (blockWord_first_ne_zero hr b)
        · rintro ⟨t, _, ht⟩
          cases t with
          | zero => rw [blockPos_zero] at ht; omega
          | succ t' => rw [blockPos_cons_succ] at ht; omega
      · by_cases hmid : i + 1 < 2 + L
        · have hne : ¬ (∃ t ≤ (b :: bs).length, i = blockPos r (b :: bs) t) := by
            rintro ⟨t, _, ht⟩
            cases t with
            | zero => rw [blockPos_zero] at ht; omega
            | succ t' => rw [blockPos_cons_succ] at ht; omega
          constructor
          · rintro ⟨ha, hb⟩
            exfalso
            rw [List.getElem?_append_left (by simp [L]; omega),
                List.getElem?_append_right (by simp; omega)] at ha
            rw [List.getElem?_append_left (by simp [L]; omega),
                List.getElem?_append_right (by simp; omega)] at hb
            have hbi1 : (blockWord r b)[i - 2]? = some 0 := ha
            have hbi2 : (blockWord r b)[i - 2 + 1]? = some 0 := by
              have : i + 1 - 2 = i - 2 + 1 := by omega
              simpa [this] using hb
            apply blockWord_no_zero_zero hr b
            refine ⟨(blockWord r b).take (i - 2), (blockWord r b).drop (i - 2 + 2), ?_⟩
            have hlt1 : i - 2 < (blockWord r b).length := by omega
            have hlt2 : i - 2 + 1 < (blockWord r b).length := by omega
            have htake2 : ((blockWord r b).drop (i - 2)).take 2 = [0, 0] := by
              apply List.ext_getElem
              · simp; omega
              · intro j hj1 hj2
                simp only [List.length_cons, List.length_nil] at hj2
                have hget : (((blockWord r b).drop (i - 2)).take 2)[j]'hj1 =
                    (blockWord r b)[i - 2 + j]'(by omega) := by simp
                rw [hget]
                apply getElem_of_getElem?_eq_some
                rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
                · simpa using hbi1
                · simpa using hbi2
            calc (blockWord r b).take (i - 2) ++ [0, 0] ++ (blockWord r b).drop (i - 2 + 2)
                = (blockWord r b).take (i - 2) ++ ((blockWord r b).drop (i - 2)).take 2 ++
                    (blockWord r b).drop (i - 2 + 2) := by rw [htake2]
              _ = (blockWord r b).take (i - 2 + 2) ++ (blockWord r b).drop (i - 2 + 2) := by
                    rw [List.take_add]
              _ = blockWord r b := List.take_append_drop _ _
          · intro h; exact absurd h hne
        · by_cases hend : i = 1 + L
          · subst hend
            have hget : (([0, 0] ++ blockWord r b) ++ (renderBlocks r bs ++ [0, 0]))[1 + L]? =
                some ((blockWord r b)[L - 1]'(by omega)) := by
              rw [List.getElem?_append_left (by simp [L]; omega),
                  List.getElem?_append_right (by simp; omega)]
              have hsub : 1 + L - ([0, 0] : List ℕ).length = L - 1 := by simp; omega
              rw [hsub, List.getElem?_eq_getElem (by omega)]
            rw [hget]
            constructor
            · rintro ⟨ha, _⟩
              exact absurd (Option.some.inj ha) (blockWord_last_ne_zero hr b)
            · rintro ⟨t, _, ht⟩
              cases t with
              | zero => rw [blockPos_zero] at ht; omega
              | succ t' => rw [blockPos_cons_succ] at ht; omega
          · have hge : 2 + L ≤ i := by omega
            have hlen_hd : ([0, 0] ++ blockWord r b).length = 2 + L := by simp [L]; omega
            have hgetA : (([0, 0] ++ blockWord r b) ++ (renderBlocks r bs ++ [0, 0]))[i]? =
                (renderBlocks r bs ++ [0, 0])[i - (2 + L)]? := by
              rw [List.getElem?_append_right (by omega), hlen_hd]
            have hgetB : (([0, 0] ++ blockWord r b) ++ (renderBlocks r bs ++ [0, 0]))[i + 1]? =
                (renderBlocks r bs ++ [0, 0])[i - (2 + L) + 1]? := by
              rw [List.getElem?_append_right (by omega), hlen_hd,
                  show i + 1 - (2 + L) = i - (2 + L) + 1 by omega]
            rw [hgetA, hgetB, ih (i - (2 + L))]
            constructor
            · rintro ⟨t', ht', hi'⟩
              refine ⟨t' + 1, by simp; omega, ?_⟩
              rw [blockPos_cons_succ]; omega
            · rintro ⟨t, ht, hi⟩
              cases t with
              | zero => rw [blockPos_zero] at hi; omega
              | succ t' =>
                rw [blockPos_cons_succ] at hi
                exact ⟨t', by simp at ht; omega, by omega⟩

/-- **Exact `00`-Block Infix Parsing:** If `renderBlocks r bs₁ ++ [0, 0]` occurs at offset `i`
    inside `renderBlocks r bs ++ [0, 0]`, then `i = blockPos r bs t` and `(bs.drop t).take bs₁.length = bs₁`. -/
theorem infix_renderBlocks_parse {r : ℕ} (hr : 2 ≤ r)
    {bs bs₁ : List (ElemBlock (2 * r + 1))} {preW sufW : List ℕ}
    (h : preW ++ (renderBlocks r bs₁ ++ [0, 0]) ++ sufW = renderBlocks r bs ++ [0, 0]) :
    ∃ t ≤ bs.length, preW.length = blockPos r bs t ∧ (bs.drop t).take bs₁.length = bs₁ := by
  induction bs₁ generalizing preW with
  | nil =>
    have h0 : (renderBlocks r bs ++ [0, 0])[preW.length]? = some 0 := by
      rw [← h, List.getElem?_append_left (by simp [renderBlocks_nil]),
          List.getElem?_append_right (le_refl _)]; simp [renderBlocks_nil]
    have h1 : (renderBlocks r bs ++ [0, 0])[preW.length + 1]? = some 0 := by
      rw [← h, List.getElem?_append_left (by simp [renderBlocks_nil]),
          List.getElem?_append_right (by omega)]
      have : preW.length + 1 - preW.length = 1 := by omega
      simp [renderBlocks_nil, this]
    rcases (renderBlocks_zero_zero_iff hr bs preW.length).mp ⟨h0, h1⟩ with ⟨t, ht, hpos⟩
    exact ⟨t, ht, hpos, by simp⟩
  | cons b bs₁ ih =>
    have h0 : (renderBlocks r bs ++ [0, 0])[preW.length]? = some 0 := by
      rw [← h, List.getElem?_append_left (by simp [renderBlocks_cons]),
          List.getElem?_append_right (le_refl _)]
      simp [renderBlocks_cons]
    have h1 : (renderBlocks r bs ++ [0, 0])[preW.length + 1]? = some 0 := by
      rw [← h, List.getElem?_append_left (by simp [renderBlocks_cons]),
          List.getElem?_append_right (by omega)]
      have : preW.length + 1 - preW.length = 1 := by omega
      simp [renderBlocks_cons, this]
    rcases (renderBlocks_zero_zero_iff hr bs preW.length).mp ⟨h0, h1⟩ with ⟨t, ht, hpos⟩
    have hnext : (preW ++ [0, 0] ++ blockWord r b) ++ (renderBlocks r bs₁ ++ [0, 0]) ++ sufW =
        renderBlocks r bs ++ [0, 0] := by
      simpa [renderBlocks_cons, List.append_assoc] using h
    rcases ih hnext with ⟨t', ht', hpos', htake'⟩
    have ht_lt : t < t' := by
      have hlt : blockPos r bs t < blockPos r bs t' := by
        rw [← hpos, ← hpos']; simp [List.length_append]
      by_contra hge
      push Not at hge
      rcases eq_or_lt_of_le hge with rfl | hgt
      · exact lt_irrefl _ hlt
      · exact lt_asymm hlt (blockPos_strictMono hr bs hgt ht)
    have ht'_eq : t' = t + 1 := by
      by_contra hne
      have hlt1 : t + 1 < t' := by omega
      have hbp1 : blockPos r bs t < blockPos r bs (t + 1) :=
        blockPos_strictMono hr bs (by omega) (by omega)
      have hbp2 : blockPos r bs (t + 1) < blockPos r bs t' :=
        blockPos_strictMono hr bs hlt1 ht'
      have hzz := (renderBlocks_zero_zero_iff hr bs (blockPos r bs (t + 1))).mpr
        ⟨t + 1, by omega, rfl⟩
      set idx := blockPos r bs (t + 1)
      have hidx_gt : preW.length < idx := by omega
      have hidx_lt : idx < preW.length + 2 + (blockWord r b).length := by
        rw [← hpos'] at hbp2
        simp only [List.length_append, List.length_cons, List.length_nil] at hbp2
        omega
      have hslice : ((renderBlocks r bs ++ [0, 0]).drop preW.length).take (2 + (blockWord r b).length) =
          [0, 0] ++ blockWord r b := by
        have hrew : preW ++ (([0, 0] ++ blockWord r b) ++ (renderBlocks r bs₁ ++ [0, 0] ++ sufW)) =
            renderBlocks r bs ++ [0, 0] := by simpa [List.append_assoc] using hnext
        rw [← hrew, List.drop_left]
        have hlen2 : ([0, 0] ++ blockWord r b).length = 2 + (blockWord r b).length := by simp; omega
        rw [← hlen2, List.take_left]
      have hget_sub : ∀ j, j < 2 + (blockWord r b).length →
          (renderBlocks r bs ++ [0, 0])[preW.length + j]? = ([0, 0] ++ blockWord r b)[j]? := by
        intro j hj
        have := congrArg (fun l => l[j]?) hslice
        rw [List.getElem?_take_of_lt hj, List.getElem?_drop] at this
        exact this
      have hja : idx - preW.length < 2 + (blockWord r b).length := by omega
      have hg0 : ([0, 0] ++ blockWord r b)[idx - preW.length]? = some 0 := by
        rw [← hget_sub _ hja, show preW.length + (idx - preW.length) = idx by omega]
        exact hzz.1
      by_cases hj1 : idx - preW.length = 1
      · have hg1 : ([0, 0] ++ blockWord r b)[2]? = some 0 := by
          rw [← hget_sub 2 (by have := blockWord_length_pos hr b; omega),
              show preW.length + 2 = idx + 1 by omega]
          exact hzz.2
        rw [List.getElem?_append_right (by simp)] at hg1
        have h0' : (blockWord r b)[0]? = some 0 := by simpa using hg1
        rw [List.getElem?_eq_getElem (blockWord_length_pos hr b)] at h0'
        exact blockWord_first_ne_zero hr b (Option.some.inj h0')
      · by_cases hjlast : idx - preW.length = 1 + (blockWord r b).length
        · rw [hjlast, List.getElem?_append_right (by simp; have := blockWord_length_pos hr b; omega)] at hg0
          have hsub : 1 + (blockWord r b).length - ([0, 0] : List ℕ).length = (blockWord r b).length - 1 := by
            have := blockWord_length_pos hr b; simp; omega
          rw [hsub, List.getElem?_eq_getElem (by have := blockWord_length_pos hr b; omega)] at hg0
          exact blockWord_last_ne_zero hr b (Option.some.inj hg0)
        · have hj2 : idx - preW.length + 1 < 2 + (blockWord r b).length := by omega
          have hg1 : ([0, 0] ++ blockWord r b)[idx - preW.length + 1]? = some 0 := by
            rw [← hget_sub _ hj2, show preW.length + (idx - preW.length + 1) = idx + 1 by omega]
            exact hzz.2
          rw [List.getElem?_append_right (by simp; omega)] at hg0 hg1
          set k := idx - preW.length - 2
          have hk0 : (blockWord r b)[k]? = some 0 := by simpa [k] using hg0
          have hk1 : (blockWord r b)[k + 1]? = some 0 := by
            have : idx - preW.length - 1 = k + 1 := by omega
            have hg1' : (blockWord r b)[idx - preW.length + 1 - 2]? = some 0 := by simpa using hg1
            rw [show idx - preW.length + 1 - 2 = k + 1 by omega] at hg1'
            exact hg1'
          apply blockWord_no_zero_zero hr b
          refine ⟨(blockWord r b).take k, (blockWord r b).drop (k + 2), ?_⟩
          have htake2 : ((blockWord r b).drop k).take 2 = [0, 0] := by
            apply List.ext_getElem
            · simp; omega
            · intro j hjj1 hjj2
              simp only [List.length_cons, List.length_nil] at hjj2
              have : (((blockWord r b).drop k).take 2)[j]'hjj1 = (blockWord r b)[k + j]'(by omega) := by
                simp
              rw [this]
              apply getElem_of_getElem?_eq_some
              rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
              · simpa using hk0
              · simpa using hk1
          calc (blockWord r b).take k ++ [0, 0] ++ (blockWord r b).drop (k + 2)
              = (blockWord r b).take k ++ ((blockWord r b).drop k).take 2 ++ (blockWord r b).drop (k + 2) := by
                  rw [htake2]
            _ = (blockWord r b).take (k + 2) ++ (blockWord r b).drop (k + 2) := by rw [List.take_add]
            _ = blockWord r b := List.take_append_drop _ _
    subst ht'_eq
    have ht_lt_len : t < bs.length := by omega
    have hbt : bs[t]'ht_lt_len = b := by
      apply blockWord_injective hr
      have htake_bs : bs.take (t + 1) = bs.take t ++ [bs[t]'ht_lt_len] :=
        List.take_succ_eq_append_getElem ht_lt_len
      have hrb : renderBlocks r (bs.take (t + 1)) =
          renderBlocks r (bs.take t) ++ ([0, 0] ++ blockWord r (bs[t]'ht_lt_len)) := by
        rw [htake_bs, renderBlocks_append, renderBlocks_cons, renderBlocks_nil, List.append_nil]
      have hdrop_bs : (renderBlocks r bs ++ [0, 0]).drop (blockPos r bs t) =
          [0, 0] ++ blockWord r (bs[t]'ht_lt_len) ++ (renderBlocks r (bs.drop (t + 1)) ++ [0, 0]) := by
        have hsp : renderBlocks r bs ++ [0, 0] =
            renderBlocks r (bs.take t) ++ ([0, 0] ++ blockWord r (bs[t]'ht_lt_len) ++
              (renderBlocks r (bs.drop (t + 1)) ++ [0, 0])) := by
          have hbs_eq : bs = bs.take t ++ [bs[t]'ht_lt_len] ++ bs.drop (t + 1) := by
            rw [← htake_bs, List.take_append_drop]
          calc renderBlocks r bs ++ [0, 0]
              = renderBlocks r (bs.take t ++ [bs[t]'ht_lt_len] ++ bs.drop (t + 1)) ++ [0, 0] := by rw [← hbs_eq]
            _ = renderBlocks r (bs.take t) ++ ([0, 0] ++ blockWord r (bs[t]'ht_lt_len) ++
                  (renderBlocks r (bs.drop (t + 1)) ++ [0, 0])) := by
                rw [renderBlocks_append, renderBlocks_append, renderBlocks_cons, renderBlocks_nil]
                simp [List.append_assoc]
        unfold blockPos
        rw [hsp, List.drop_left]
      have hdrop_pre : (renderBlocks r bs ++ [0, 0]).drop preW.length =
          [0, 0] ++ blockWord r b ++ (renderBlocks r bs₁ ++ [0, 0]) ++ sufW := by
        have hrew : renderBlocks r bs ++ [0, 0] =
            preW ++ ([0, 0] ++ blockWord r b ++ (renderBlocks r bs₁ ++ [0, 0]) ++ sufW) := by
          simpa [List.append_assoc] using hnext.symm
        rw [hrew, List.drop_left]
      have heq_drop : [0, 0] ++ blockWord r b ++ (renderBlocks r bs₁ ++ [0, 0]) ++ sufW =
          [0, 0] ++ blockWord r (bs[t]'ht_lt_len) ++ (renderBlocks r (bs.drop (t + 1)) ++ [0, 0]) := by
        rw [← hdrop_pre, hpos, hdrop_bs]
      have hlen_eq : (blockWord r b).length = (blockWord r (bs[t]'ht_lt_len)).length := by
        have hlen_bp : blockPos r bs (t + 1) = blockPos r bs t + (2 + (blockWord r (bs[t]'ht_lt_len)).length) := by
          unfold blockPos; rw [hrb, List.length_append]; simp; omega
        rw [← hpos, ← hpos'] at hlen_bp
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen_bp
        omega
      have htake_eq := congrArg (List.take (2 + (blockWord r b).length)) heq_drop
      have hl1 : ([0, 0] ++ blockWord r b ++ (renderBlocks r bs₁ ++ [0, 0]) ++ sufW).take
          (2 + (blockWord r b).length) = [0, 0] ++ blockWord r b := by
        have hlen2 : ([0, 0] ++ blockWord r b).length = 2 + (blockWord r b).length := by simp; omega
        have hrew : [0, 0] ++ blockWord r b ++ (renderBlocks r bs₁ ++ [0, 0]) ++ sufW =
            ([0, 0] ++ blockWord r b) ++ (renderBlocks r bs₁ ++ [0, 0] ++ sufW) := by
          simp [List.append_assoc]
        rw [hrew, ← hlen2, List.take_left]
      have hl2 : ([0, 0] ++ blockWord r (bs[t]'ht_lt_len) ++ (renderBlocks r (bs.drop (t + 1)) ++ [0, 0])).take
          (2 + (blockWord r b).length) = [0, 0] ++ blockWord r (bs[t]'ht_lt_len) := by
        rw [hlen_eq]
        have hlen2 : ([0, 0] ++ blockWord r (bs[t]'ht_lt_len)).length = 2 + (blockWord r (bs[t]'ht_lt_len)).length := by
          simp; omega
        rw [← hlen2, List.take_left]
      rw [hl1, hl2] at htake_eq
      exact (List.append_right_inj [0, 0]).mp htake_eq.symm
    refine ⟨t, by omega, hpos, ?_⟩
    have hdrop_cons : bs.drop t = bs[t]'ht_lt_len :: bs.drop (t + 1) :=
      List.drop_eq_getElem_cons ht_lt_len
    rw [hdrop_cons, hbt, List.length_cons, List.take_succ_cons, htake']

/-- Any `[0, 0]`-free factor of `renderBlocks r bs ++ [0, 0]` has length `≤ 1` or lies inside
    `[0] ++ blockWord r b ++ [0]` for some `b ∈ bs`. -/
lemma factor_no_zero_zero_in_block {r : ℕ} (hr : 2 ≤ r) {bs : List (ElemBlock (2 * r + 1))} {u : List ℕ}
    (hu : u <:+: renderBlocks r bs ++ [0, 0]) (hno : ¬ ([0, 0] <:+: u)) :
    u.length ≤ 1 ∨ ∃ b ∈ bs, u <:+: [0] ++ blockWord r b ++ [0] := by
  induction bs with
  | nil =>
    left
    rcases hu with ⟨s, t, hst⟩
    simp only [renderBlocks_nil, List.nil_append] at hst
    have hle : u.length ≤ 2 := by
      have := congrArg List.length hst; simp at this; omega
    by_contra hgt
    have hu2 : u.length = 2 := by omega
    have hs0 : s = [] := by
      have := congrArg List.length hst; simp at this
      exact List.eq_nil_of_length_eq_zero (by omega)
    have ht0 : t = [] := by
      have := congrArg List.length hst; simp at this
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst hs0 ht0
    simp at hst
    exact hno (hst ▸ List.infix_refl _)
  | cons b bs ih =>
    rw [renderBlocks_cons] at hu
    rcases hu with ⟨s, t, hst⟩
    have hrew : [0, 0] ++ blockWord r b ++ renderBlocks r bs ++ [0, 0] =
        ([0, 0] ++ blockWord r b) ++ (renderBlocks r bs ++ [0, 0]) := by
      simp [List.append_assoc]
    rw [hrew] at hst
    set Mlen := 2 + (blockWord r b).length
    have hlen_hd : ([0, 0] ++ blockWord r b).length = Mlen := by simp [Mlen]; omega
    by_cases hright : Mlen ≤ s.length
    · have hinf : u <:+: renderBlocks r bs ++ [0, 0] := by
        refine ⟨s.drop Mlen, t, ?_⟩
        have h1 := congrArg (List.drop Mlen) hst
        rw [← hlen_hd, List.drop_left, hlen_hd] at h1
        have h2 : (s ++ u ++ t).drop Mlen = s.drop Mlen ++ u ++ t := by
          rw [List.append_assoc, List.drop_append_of_le_length hright, List.append_assoc]
        rw [h2] at h1; exact h1
      rcases ih hinf with hlen1 | ⟨b', hb', hsub⟩
      · exact Or.inl hlen1
      · exact Or.inr ⟨b', List.mem_cons_of_mem b hb', hsub⟩
    · by_cases hleft : s.length + u.length ≤ Mlen + 1
      · by_cases hs0 : s.length = 0
        · left
          by_contra hgt
          have hs_nil : s = [] := List.eq_nil_of_length_eq_zero hs0
          subst hs_nil
          apply hno
          refine ⟨[], u.drop 2, ?_⟩
          have hu2 : u.take 2 = [0, 0] := by
            have h1 := congrArg (List.take 2) hst
            have hl : ([] ++ u ++ t).take 2 = u.take 2 := by
              simp [List.take_append_of_le_length (show 2 ≤ u.length by omega)]
            have hr' : (([0, 0] ++ blockWord r b) ++ (renderBlocks r bs ++ [0, 0])).take 2 = [0, 0] := by
              simp [List.append_assoc]
            rw [hl, hr'] at h1; exact h1
          simp [← hu2]
        · right
          refine ⟨b, List.mem_cons_self, ?_⟩
          have htake_big : (([0, 0] ++ blockWord r b) ++ (renderBlocks r bs ++ [0, 0])).take (Mlen + 1) =
              [0, 0] ++ blockWord r b ++ [0] := by
            have hfirst : (renderBlocks r bs ++ [0, 0]).take 1 = [0] := by
              cases bs with
              | nil => rfl
              | cons b' bs' => simp [renderBlocks_cons]
            rw [List.take_append, hlen_hd, List.take_of_length_le (by omega),
                show Mlen + 1 - Mlen = 1 by omega, hfirst]
          have h1 := congrArg (List.take (Mlen + 1)) hst
          rw [htake_big] at h1
          have h2 : (s ++ u ++ t).take (Mlen + 1) = s ++ u ++ t.take (Mlen + 1 - (s.length + u.length)) := by
            rw [List.take_append, List.take_of_length_le (by simp; omega)]
            simp [List.length_append]
          rw [h2] at h1
          have hdrop1 := congrArg (List.drop 1) h1
          have hdrop_s : (s ++ u ++ t.take (Mlen + 1 - (s.length + u.length))).drop 1 =
              s.drop 1 ++ u ++ t.take (Mlen + 1 - (s.length + u.length)) := by
            rw [List.append_assoc, List.drop_append_of_le_length (by omega), List.append_assoc]
          rw [hdrop_s] at hdrop1
          exact ⟨s.drop 1, t.take (Mlen + 1 - (s.length + u.length)), by simpa using hdrop1⟩
      · exfalso
        apply hno
        have hzz : (renderBlocks r bs ++ [0, 0]).take 2 = [0, 0] := by
          cases bs with
          | nil => rfl
          | cons b' bs' => simp [renderBlocks_cons]
        have h1 := congrArg (fun l => (l.drop Mlen).take 2) hst
        rw [← hlen_hd, List.drop_left, hzz, hlen_hd] at h1
        have h2 : ((s ++ u ++ t).drop Mlen).take 2 = (u.drop (Mlen - s.length)).take 2 := by
          have hdrop_sut : (s ++ u ++ t).drop Mlen = u.drop (Mlen - s.length) ++ t := by
            rw [List.append_assoc, List.drop_append]
            rw [List.drop_eq_nil_of_le (by omega : s.length ≤ Mlen), List.nil_append]
            rw [List.drop_append_of_le_length (by omega)]
          rw [hdrop_sut, List.take_append_of_le_length (by simp; omega)]
        rw [h2] at h1
        refine ⟨u.take (Mlen - s.length), u.drop (Mlen - s.length + 2), ?_⟩
        calc u.take (Mlen - s.length) ++ [0, 0] ++ u.drop (Mlen - s.length + 2)
            = u.take (Mlen - s.length) ++ (u.drop (Mlen - s.length)).take 2 ++
                u.drop (Mlen - s.length + 2) := by rw [h1]
          _ = u.take (Mlen - s.length + 2) ++ u.drop (Mlen - s.length + 2) := by rw [List.take_add]
          _ = u := List.take_append_drop _ _

/-! ### Expanding `Sym k` to `ElemBlock k` and `ValidZ` Invariants -/

def expandSym (k : ℕ) (hk : 1 ≤ k) : Sym k → List (ElemBlock k)
  | .A => [(false, ⟨k - 1, by omega⟩), (false, ⟨k - 1, by omega⟩)]
  | .B => [(true, ⟨k - 1, by omega⟩), (true, ⟨k - 1, by omega⟩)]
  | .beta j => [(true, j)]
  | .alpha j => [(false, j)]

def expandWord (k : ℕ) (hk : 1 ≤ k) (z : List (Sym k)) : List (ElemBlock k) :=
  z.flatMap (expandSym k hk)

lemma expandWord_append (k : ℕ) (hk : 1 ≤ k) (u v : List (Sym k)) :
    expandWord k hk (u ++ v) = expandWord k hk u ++ expandWord k hk v :=
  List.flatMap_append

lemma piBlock_eq_render_expand (r : ℕ) (x : Sym (2 * r + 1)) :
    piBlock r x = renderBlocks r (expandSym (2 * r + 1) (by omega) x) := by
  cases x with
  | A =>
    simp [piBlock, expandSym, renderBlocks, blockWord, Ptop2, Pext_top, List.append_assoc]
  | B =>
    simp [piBlock, expandSym, renderBlocks, blockWord, Ptop2, Pext_top, tau_zero, List.append_assoc]
  | beta j =>
    simp [piBlock, expandSym, renderBlocks, blockWord]
  | alpha j =>
    simp [piBlock, expandSym, renderBlocks, blockWord]

lemma piWord_eq_renderBlocks (r : ℕ) (z : List (Sym (2 * r + 1))) :
    piWord r z = renderBlocks r (expandWord (2 * r + 1) (by omega) z) := by
  induction z with
  | nil => rfl
  | cons x xs ih =>
    simp only [piWord, List.flatMap_cons, expandWord, renderBlocks_append,
      piBlock_eq_render_expand]
    exact congrArg _ ih

/-- Local adjacency invariants of every word `σ_k^t(A)` and `σ_k^t(B)`. -/
structure ValidZ (k : ℕ) (hk : 1 ≤ k) (z : List (Sym k)) : Prop where
  nonempty : z ≠ []
  first_AB : z[0]? = some .A ∨ z[0]? = some .B
  last_AB : z[z.length - 1]? = some .A ∨ z[z.length - 1]? = some .B
  no_AA : ∀ i, ¬ (z[i]? = some .A ∧ z[i + 1]? = some .A)
  no_BB : ∀ i, ¬ (z[i]? = some .B ∧ z[i + 1]? = some .B)
  beta_flank : ∀ i j, z[i]? = some (.beta j) → 0 < i ∧ z[i - 1]? = some .A ∧ z[i + 1]? = some .A
  alpha_flank : ∀ i j, z[i]? = some (.alpha j) → 0 < i ∧ z[i - 1]? = some .B ∧ z[i + 1]? = some .B

lemma ValidZ.map_flip {k : ℕ} {hk : 1 ≤ k} {z : List (Sym k)} (hz : ValidZ k hk z) :
    ValidZ k hk (z.map flipSym) where
  nonempty := by simpa using hz.nonempty
  first_AB := by
    rw [List.getElem?_map]
    rcases hz.first_AB with h | h <;> simp [h, flipSym]
  last_AB := by
    rw [List.length_map, List.getElem?_map]
    rcases hz.last_AB with h | h <;> simp [h, flipSym]
  no_AA := by
    intro i ⟨h1, h2⟩
    rw [List.getElem?_map] at h1 h2
    cases hzi : z[i]? with
    | none => simp [hzi] at h1
    | some x =>
      cases hz1 : z[i + 1]? with
      | none => simp [hz1] at h2
      | some y =>
        rw [hzi] at h1; rw [hz1] at h2
        have hx : x = .B := by cases x <;> simp [flipSym] at h1; rfl
        have hy : y = .B := by cases y <;> simp [flipSym] at h2; rfl
        exact hz.no_BB i ⟨hx ▸ hzi, hy ▸ hz1⟩
  no_BB := by
    intro i ⟨h1, h2⟩
    rw [List.getElem?_map] at h1 h2
    cases hzi : z[i]? with
    | none => simp [hzi] at h1
    | some x =>
      cases hz1 : z[i + 1]? with
      | none => simp [hz1] at h2
      | some y =>
        rw [hzi] at h1; rw [hz1] at h2
        have hx : x = .A := by cases x <;> simp [flipSym] at h1; rfl
        have hy : y = .A := by cases y <;> simp [flipSym] at h2; rfl
        exact hz.no_AA i ⟨hx ▸ hzi, hy ▸ hz1⟩
  beta_flank := by
    intro i j hi
    rw [List.getElem?_map] at hi
    cases hzi : z[i]? with
    | none => simp [hzi] at hi
    | some x =>
      rw [hzi] at hi
      have hx : x = .alpha j := by
        cases x with
        | alpha j' => simp [flipSym] at hi; rw [hi]
        | _ => simp [flipSym] at hi
      rcases hz.alpha_flank i j (hx ▸ hzi) with ⟨hp, hm, hn⟩
      exact ⟨hp, by rw [List.getElem?_map, hm]; rfl, by rw [List.getElem?_map, hn]; rfl⟩
  alpha_flank := by
    intro i j hi
    rw [List.getElem?_map] at hi
    cases hzi : z[i]? with
    | none => simp [hzi] at hi
    | some x =>
      rw [hzi] at hi
      have hx : x = .beta j := by
        cases x with
        | beta j' => simp [flipSym] at hi; rw [hi]
        | _ => simp [flipSym] at hi
      rcases hz.beta_flank i j (hx ▸ hzi) with ⟨hp, hm, hn⟩
      exact ⟨hp, by rw [List.getElem?_map, hm]; rfl, by rw [List.getElem?_map, hn]; rfl⟩

lemma validZ_singleton_A (k : ℕ) (hk : 1 ≤ k) : ValidZ k hk [.A] where
  nonempty := by simp
  first_AB := Or.inl rfl
  last_AB := Or.inl rfl
  no_AA := by intro i ⟨h1, h2⟩; cases i <;> simp at h1 h2
  no_BB := by intro i ⟨h1, _⟩; cases i <;> simp at h1
  beta_flank := by intro i j h; cases i <;> simp at h
  alpha_flank := by intro i j h; cases i <;> simp at h

/-- Position map of `σ_k`-images inside `sigmaList k hk z`. -/
def symPos (k : ℕ) (hk : 1 ≤ k) (z : List (Sym k)) (t : ℕ) : ℕ :=
  (sigmaList k hk (z.take t)).length

lemma symPos_zero (k : ℕ) (hk : 1 ≤ k) (z : List (Sym k)) : symPos k hk z 0 = 0 := rfl

lemma sigma_length_pos (k : ℕ) (hk : 1 ≤ k) (x : Sym k) : 0 < (sigma k hk x).length := by
  cases x with
  | A => simp [sigma]
  | B => simp [sigma]
  | beta j => simp [sigma]; split_ifs <;> simp
  | alpha j => simp [sigma]; split_ifs <;> simp

lemma symPos_succ (k : ℕ) (hk : 1 ≤ k) {z : List (Sym k)} {t : ℕ} (ht : t < z.length) :
    symPos k hk z (t + 1) = symPos k hk z t + (sigma k hk (z[t]'ht)).length := by
  unfold symPos
  rw [List.take_succ_eq_append_getElem ht, sigmaList_append, List.length_append]
  simp [sigmaList]

lemma symPos_last (k : ℕ) (hk : 1 ≤ k) (z : List (Sym k)) :
    symPos k hk z z.length = (sigmaList k hk z).length := by
  unfold symPos; simp

lemma symPos_strictMono (k : ℕ) (hk : 1 ≤ k) (z : List (Sym k))
    {t₁ t₂ : ℕ} (h12 : t₁ < t₂) (h2 : t₂ ≤ z.length) :
    symPos k hk z t₁ < symPos k hk z t₂ := by
  induction t₂ with
  | zero => omega
  | succ m ih =>
    have hstep : symPos k hk z m < symPos k hk z (m + 1) := by
      rw [symPos_succ k hk (by omega)]
      have := sigma_length_pos k hk (z[m]'(by omega)); omega
    by_cases h1m : t₁ = m
    · subst h1m; exact hstep
    · exact (ih (by omega) (by omega)).trans hstep

/-- Every position `i < (sigmaList k hk z).length` lies inside a unique `σ_k`-image `z[t]` at
    offset `d < (sigma k hk z[t]).length`. -/
lemma sigmaList_locate (k : ℕ) (hk : 1 ≤ k) (z : List (Sym k)) {i : ℕ}
    (hi : i < (sigmaList k hk z).length) :
    ∃ (t : ℕ) (ht : t < z.length) (d : ℕ) (hd : d < (sigma k hk (z[t]'ht)).length),
      i = symPos k hk z t + d ∧
      (sigmaList k hk z)[i]? = some ((sigma k hk (z[t]'ht))[d]'hd) := by
  induction z generalizing i with
  | nil => simp [sigmaList] at hi
  | cons x xs ih =>
    simp only [sigmaList, List.flatMap_cons, List.length_append] at hi
    by_cases h1 : i < (sigma k hk x).length
    · refine ⟨0, by simp, i, h1, by simp [symPos_zero], ?_⟩
      simp only [sigmaList, List.flatMap_cons, List.getElem?_append_left h1, List.getElem?_eq_getElem h1]
      rfl
    · have hi' : i - (sigma k hk x).length < (sigmaList k hk xs).length := by
        unfold sigmaList; omega
      rcases ih hi' with ⟨t', ht', d, hd, hpos, hget⟩
      refine ⟨t' + 1, by simp; omega, d, hd, ?_, ?_⟩
      · unfold symPos at hpos ⊢
        simp only [List.take_succ_cons, sigmaList, List.flatMap_cons, List.length_append] at hpos ⊢
        omega
      · simp only [sigmaList, List.flatMap_cons, List.getElem?_append_right (by omega : (sigma k hk x).length ≤ i)]
        exact hget

/-- `sigmaList` preserves `ValidZ`. -/
theorem validZ_sigmaList {k : ℕ} {hk : 1 ≤ k} {z : List (Sym k)} (hz : ValidZ k hk z) :
    ValidZ k hk (sigmaList k hk z) := by
  have hget_at : ∀ (t : ℕ) (ht : t < z.length) (d : ℕ) (hd : d < (sigma k hk (z[t]'ht)).length),
      (sigmaList k hk z)[symPos k hk z t + d]? = some ((sigma k hk (z[t]'ht))[d]'hd) :=
    fun t ht d hd => flatMap_getElem?_at (sigma k hk) z ht hd
  have hfirst_sym : ∀ (t : ℕ) (ht : t < z.length),
      (sigma k hk (z[t]'ht))[0]'(sigma_length_pos k hk _) =
        match z[t]'ht with
        | .A => .A
        | .B => .B
        | .beta j => if h : j.val + 1 < k then .beta ⟨j.val + 1, h⟩ else .B
        | .alpha j => if h : j.val + 1 < k then .alpha ⟨j.val + 1, h⟩ else .A := by
    intro t ht
    cases z[t]'ht with
    | A => rfl
    | B => rfl
    | beta j => simp only [sigma]; split_ifs <;> rfl
    | alpha j => simp only [sigma]; split_ifs <;> rfl
  have hlast_sym_aux : ∀ x : Sym k,
      (sigma k hk x)[(sigma k hk x).length - 1]'(by have := sigma_length_pos k hk x; omega) =
        match x with
        | .A => .A
        | .B => .B
        | .beta j => if h : j.val + 1 < k then .beta ⟨j.val + 1, h⟩ else .B
        | .alpha j => if h : j.val + 1 < k then .alpha ⟨j.val + 1, h⟩ else .A := by
    intro x
    cases x with
    | A => rfl
    | B => rfl
    | beta j => simp only [sigma]; split_ifs <;> rfl
    | alpha j => simp only [sigma]; split_ifs <;> rfl
  have hlast_sym : ∀ (t : ℕ) (ht : t < z.length),
      (sigma k hk (z[t]'ht))[(sigma k hk (z[t]'ht)).length - 1]'(by
        have := sigma_length_pos k hk (z[t]'ht); omega) =
        match z[t]'ht with
        | .A => .A
        | .B => .B
        | .beta j => if h : j.val + 1 < k then .beta ⟨j.val + 1, h⟩ else .B
        | .alpha j => if h : j.val + 1 < k then .alpha ⟨j.val + 1, h⟩ else .A :=
    fun t ht => hlast_sym_aux (z[t]'ht)
  have hz_pos : 0 < z.length := List.length_pos_iff_ne_nil.mpr hz.nonempty
  have hne : sigmaList k hk z ≠ [] := by
    intro h
    have h0 := hget_at 0 hz_pos 0 (sigma_length_pos k hk _)
    rw [h] at h0; simp at h0
  have hfirst : (sigmaList k hk z)[0]? = some .A ∨ (sigmaList k hk z)[0]? = some .B := by
    have h0 := hget_at 0 hz_pos 0 (sigma_length_pos k hk _)
    rw [symPos_zero, Nat.zero_add, hfirst_sym 0 hz_pos] at h0
    rcases hz.first_AB with ha | hb
    · have := getElem_of_getElem?_eq_some hz_pos ha; rw [this] at h0; exact Or.inl h0
    · have := getElem_of_getElem?_eq_some hz_pos hb; rw [this] at h0; exact Or.inr h0
  have hlast : (sigmaList k hk z)[(sigmaList k hk z).length - 1]? = some .A ∨
      (sigmaList k hk z)[(sigmaList k hk z).length - 1]? = some .B := by
    have hlt : z.length - 1 < z.length := by omega
    have hpos : (sigmaList k hk z).length =
        symPos k hk z (z.length - 1) + (sigma k hk (z[z.length - 1]'hlt)).length := by
      have hsucc := symPos_succ k hk hlt
      rw [show z.length - 1 + 1 = z.length by omega, symPos_last] at hsucc
      exact hsucc
    have hlenp := sigma_length_pos k hk (z[z.length - 1]'hlt)
    have hlast_eq : (sigmaList k hk z).length - 1 =
        symPos k hk z (z.length - 1) + ((sigma k hk (z[z.length - 1]'hlt)).length - 1) := by omega
    rw [hlast_eq, hget_at (z.length - 1) hlt _ (by omega), hlast_sym (z.length - 1) hlt]
    rcases hz.last_AB with ha | hb
    · have := getElem_of_getElem?_eq_some hlt ha; rw [this]; exact Or.inl rfl
    · have := getElem_of_getElem?_eq_some hlt hb; rw [this]; exact Or.inr rfl
  -- Helper: no adjacent A's
  have hno_AA : ∀ i, ¬ ((sigmaList k hk z)[i]? = some .A ∧ (sigmaList k hk z)[i + 1]? = some .A) := by
    intro i ⟨h1, h2⟩
    have hi : i < (sigmaList k hk z).length := by
      by_contra hge; rw [List.getElem?_eq_none (by omega)] at h1; simp at h1
    rcases sigmaList_locate k hk z hi with ⟨t, ht, d, hd, rfl, hg1⟩
    rw [hg1] at h1
    have hA1 := Option.some.inj h1
    by_cases hd_last : d + 1 < (sigma k hk (z[t]'ht)).length
    · have hg2 := hget_at t ht (d + 1) hd_last
      rw [Nat.add_assoc, hg2] at h2
      have hA2 := Option.some.inj h2
      cases hx : z[t]'ht with
      | A =>
        simp only [hx, sigma, List.length_cons, List.length_nil] at hd_last hA1 hA2
        rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl <;> simp at hA1 hA2
      | B =>
        simp only [hx, sigma, List.length_cons, List.length_nil] at hd_last hA1 hA2
        rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl <;> simp at hA1 hA2
      | beta j => simp only [hx, sigma] at hd_last; split_ifs at hd_last <;> simp at hd_last
      | alpha j => simp only [hx, sigma] at hd_last; split_ifs at hd_last <;> simp at hd_last
    · have hnext_pos : symPos k hk z t + d + 1 = symPos k hk z (t + 1) := by
        rw [symPos_succ k hk ht]; omega
      rw [hnext_pos] at h2
      have ht1 : t + 1 < z.length := by
        by_contra hge
        have : symPos k hk z (t + 1) = (sigmaList k hk z).length := by
          have : t + 1 = z.length := by omega
          rw [this, symPos_last]
        rw [this, List.getElem?_eq_none (le_refl _)] at h2; simp at h2
      have hg2 := hget_at (t + 1) ht1 0 (sigma_length_pos k hk _)
      rw [Nat.add_zero] at hg2
      rw [hg2, hfirst_sym (t + 1) ht1] at h2
      have hA2 := Option.some.inj h2
      have hd_eq : d = (sigma k hk (z[t]'ht)).length - 1 := by omega
      have hA1' : (sigma k hk (z[t]'ht))[(sigma k hk (z[t]'ht)).length - 1]'(by
          have := sigma_length_pos k hk (z[t]'ht); omega) = .A := by
        rw [← hA1]; congr 1; exact hd_eq.symm
      rw [hlast_sym t ht] at hA1'
      have hz_t : z[t]? = some .A ∨ ∃ j, z[t]? = some (.alpha j) := by
        rw [List.getElem?_eq_getElem ht]
        cases hx : z[t]'ht with
        | A => exact Or.inl rfl
        | B => rw [hx] at hA1'; simp at hA1'
        | beta j => rw [hx] at hA1'; dsimp at hA1'; split_ifs at hA1' <;> simp at hA1'
        | alpha j => exact Or.inr ⟨j, rfl⟩
      have hz_t1 : z[t + 1]? = some .A ∨ ∃ j, z[t + 1]? = some (.alpha j) := by
        rw [List.getElem?_eq_getElem ht1]
        cases hx : z[t + 1]'ht1 with
        | A => exact Or.inl rfl
        | B => rw [hx] at hA2; simp at hA2
        | beta j => rw [hx] at hA2; dsimp at hA2; split_ifs at hA2 <;> simp at hA2
        | alpha j => exact Or.inr ⟨j, rfl⟩
      rcases hz_t with hta | ⟨j, hta⟩
      · rcases hz_t1 with ht1a | ⟨j', ht1a⟩
        · exact hz.no_AA t ⟨hta, ht1a⟩
        · have := (hz.alpha_flank (t + 1) j' ht1a).2.1
          simp only [Nat.add_sub_cancel] at this
          rw [hta] at this; simp at this
      · have := (hz.alpha_flank t j hta).2.2
        rcases hz_t1 with ht1a | ⟨j', ht1a⟩
        · rw [ht1a] at this; simp at this
        · rw [ht1a] at this; simp at this
  have hbeta_flank : ∀ i j, (sigmaList k hk z)[i]? = some (.beta j) →
      0 < i ∧ (sigmaList k hk z)[i - 1]? = some .A ∧ (sigmaList k hk z)[i + 1]? = some .A := by
    intro i j hi_eq
    have hi : i < (sigmaList k hk z).length := by
      by_contra hge; rw [List.getElem?_eq_none (by omega)] at hi_eq; simp at hi_eq
    rcases sigmaList_locate k hk z hi with ⟨t, ht, d, hd, rfl, hg⟩
    rw [hg] at hi_eq
    have heq := Option.some.inj hi_eq
    cases hx : z[t]'ht with
    | A =>
      simp only [hx, sigma, List.length_cons, List.length_nil] at hd heq
      have hd1 : d = 1 := by
        rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with rfl | rfl | rfl
        · simp at heq
        · rfl
        · simp at heq
      subst hd1
      refine ⟨by omega, ?_, ?_⟩
      · rw [show symPos k hk z t + 1 - 1 = symPos k hk z t + 0 by omega,
            hget_at t ht 0 (by rw [hx]; simp [sigma])]
        simp [hx, sigma]
      · rw [Nat.add_assoc, hget_at t ht 2 (by rw [hx]; simp [sigma])]
        simp [hx, sigma]
    | B =>
      simp only [hx, sigma, List.length_cons, List.length_nil] at hd heq
      rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with rfl | rfl | rfl <;> simp at heq
    | alpha j' =>
      simp only [hx, sigma] at hd heq
      split_ifs at hd heq <;> simp at hd heq
    | beta j' =>
      simp only [hx, sigma] at hd heq
      split_ifs at hd heq with hlt
      · have hd0 : d = 0 := by simp at hd; omega
        subst hd0
        have hfl := hz.beta_flank t j' (by rw [List.getElem?_eq_getElem ht, hx])
        have ht0 : 0 < t := hfl.1
        have hprev : z[t - 1]? = some .A := hfl.2.1
        have hnext : z[t + 1]? = some .A := hfl.2.2
        have ht1 : t + 1 < z.length := by
          by_contra hge; rw [List.getElem?_eq_none (by omega)] at hnext; simp at hnext
        have htm1 : t - 1 < z.length := by omega
        have hprev_A : z[t - 1]'htm1 = .A := getElem_of_getElem?_eq_some htm1 hprev
        have hnext_A : z[t + 1]'ht1 = .A := getElem_of_getElem?_eq_some ht1 hnext
        have hpos_t : symPos k hk z t = symPos k hk z (t - 1) + 3 := by
          have := symPos_succ k hk htm1
          rw [show t - 1 + 1 = t by omega, hprev_A] at this
          simpa [sigma] using this
        have hpos_t1 : symPos k hk z t + 1 = symPos k hk z (t + 1) := by
          rw [symPos_succ k hk ht, hx]; simp [sigma, hlt]
        refine ⟨by omega, ?_, ?_⟩
        · rw [Nat.add_zero, show symPos k hk z t - 1 = symPos k hk z (t - 1) + 2 by omega,
              hget_at (t - 1) htm1 2 (by rw [hprev_A]; simp [sigma])]
          simp [hprev_A, sigma]
        · rw [Nat.add_zero, hpos_t1, show symPos k hk z (t + 1) = symPos k hk z (t + 1) + 0 by omega,
              hget_at (t + 1) ht1 0 (by rw [hnext_A]; simp [sigma])]
          simp [hnext_A, sigma]
      · simp at hd heq
  have hno_BB : ∀ i, ¬ ((sigmaList k hk z)[i]? = some .B ∧ (sigmaList k hk z)[i + 1]? = some .B) := by
    intro i ⟨h1, h2⟩
    have hi : i < (sigmaList k hk z).length := by
      by_contra hge; rw [List.getElem?_eq_none (by omega)] at h1; simp at h1
    rcases sigmaList_locate k hk z hi with ⟨t, ht, d, hd, rfl, hg1⟩
    rw [hg1] at h1
    have hB1 := Option.some.inj h1
    by_cases hd_last : d + 1 < (sigma k hk (z[t]'ht)).length
    · have hg2 := hget_at t ht (d + 1) hd_last
      rw [Nat.add_assoc, hg2] at h2
      have hB2 := Option.some.inj h2
      cases hx : z[t]'ht with
      | A =>
        simp only [hx, sigma, List.length_cons, List.length_nil] at hd_last hB1 hB2
        rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl <;> simp at hB1 hB2
      | B =>
        simp only [hx, sigma, List.length_cons, List.length_nil] at hd_last hB1 hB2
        rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl <;> simp at hB1 hB2
      | beta j => simp only [hx, sigma] at hd_last; split_ifs at hd_last <;> simp at hd_last
      | alpha j => simp only [hx, sigma] at hd_last; split_ifs at hd_last <;> simp at hd_last
    · have hnext_pos : symPos k hk z t + d + 1 = symPos k hk z (t + 1) := by
        rw [symPos_succ k hk ht]; omega
      rw [hnext_pos] at h2
      have ht1 : t + 1 < z.length := by
        by_contra hge
        have : symPos k hk z (t + 1) = (sigmaList k hk z).length := by
          have : t + 1 = z.length := by omega
          rw [this, symPos_last]
        rw [this, List.getElem?_eq_none (le_refl _)] at h2; simp at h2
      have hg2 := hget_at (t + 1) ht1 0 (sigma_length_pos k hk _)
      rw [Nat.add_zero] at hg2
      rw [hg2, hfirst_sym (t + 1) ht1] at h2
      have hB2 := Option.some.inj h2
      have hd_eq : d = (sigma k hk (z[t]'ht)).length - 1 := by omega
      have hB1' : (sigma k hk (z[t]'ht))[(sigma k hk (z[t]'ht)).length - 1]'(by
          have := sigma_length_pos k hk (z[t]'ht); omega) = .B := by
        rw [← hB1]; congr 1; exact hd_eq.symm
      rw [hlast_sym t ht] at hB1'
      have hz_t : z[t]? = some .B ∨ ∃ j, z[t]? = some (.beta j) := by
        rw [List.getElem?_eq_getElem ht]
        cases hx : z[t]'ht with
        | B => exact Or.inl rfl
        | A => rw [hx] at hB1'; simp at hB1'
        | alpha j => rw [hx] at hB1'; dsimp at hB1'; split_ifs at hB1' <;> simp at hB1'
        | beta j => exact Or.inr ⟨j, rfl⟩
      have hz_t1 : z[t + 1]? = some .B ∨ ∃ j, z[t + 1]? = some (.beta j) := by
        rw [List.getElem?_eq_getElem ht1]
        cases hx : z[t + 1]'ht1 with
        | B => exact Or.inl rfl
        | A => rw [hx] at hB2; simp at hB2
        | alpha j => rw [hx] at hB2; dsimp at hB2; split_ifs at hB2 <;> simp at hB2
        | beta j => exact Or.inr ⟨j, rfl⟩
      rcases hz_t with htb | ⟨j, htb⟩
      · rcases hz_t1 with ht1b | ⟨j', ht1b⟩
        · exact hz.no_BB t ⟨htb, ht1b⟩
        · have := (hz.beta_flank (t + 1) j' ht1b).2.1
          simp only [Nat.add_sub_cancel] at this
          rw [htb] at this; simp at this
      · have := (hz.beta_flank t j htb).2.2
        rcases hz_t1 with ht1b | ⟨j', ht1b⟩
        · rw [ht1b] at this; simp at this
        · rw [ht1b] at this; simp at this
  have halpha_flank : ∀ i j, (sigmaList k hk z)[i]? = some (.alpha j) →
      0 < i ∧ (sigmaList k hk z)[i - 1]? = some .B ∧ (sigmaList k hk z)[i + 1]? = some .B := by
    intro i j hi_eq
    have hi : i < (sigmaList k hk z).length := by
      by_contra hge; rw [List.getElem?_eq_none (by omega)] at hi_eq; simp at hi_eq
    rcases sigmaList_locate k hk z hi with ⟨t, ht, d, hd, rfl, hg⟩
    rw [hg] at hi_eq
    have heq := Option.some.inj hi_eq
    cases hx : z[t]'ht with
    | B =>
      simp only [hx, sigma, List.length_cons, List.length_nil] at hd heq
      have hd1 : d = 1 := by
        rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with rfl | rfl | rfl
        · simp at heq
        · rfl
        · simp at heq
      subst hd1
      refine ⟨by omega, ?_, ?_⟩
      · rw [show symPos k hk z t + 1 - 1 = symPos k hk z t + 0 by omega,
            hget_at t ht 0 (by rw [hx]; simp [sigma])]
        simp [hx, sigma]
      · rw [Nat.add_assoc, hget_at t ht 2 (by rw [hx]; simp [sigma])]
        simp [hx, sigma]
    | A =>
      simp only [hx, sigma, List.length_cons, List.length_nil] at hd heq
      rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with rfl | rfl | rfl <;> simp at heq
    | beta j' =>
      simp only [hx, sigma] at hd heq
      split_ifs at hd heq <;> simp at hd heq
    | alpha j' =>
      simp only [hx, sigma] at hd heq
      split_ifs at hd heq with hlt
      · have hd0 : d = 0 := by simp at hd; omega
        subst hd0
        have hfl := hz.alpha_flank t j' (by rw [List.getElem?_eq_getElem ht, hx])
        have ht0 : 0 < t := hfl.1
        have hprev : z[t - 1]? = some .B := hfl.2.1
        have hnext : z[t + 1]? = some .B := hfl.2.2
        have ht1 : t + 1 < z.length := by
          by_contra hge; rw [List.getElem?_eq_none (by omega)] at hnext; simp at hnext
        have htm1 : t - 1 < z.length := by omega
        have hprev_B : z[t - 1]'htm1 = .B := getElem_of_getElem?_eq_some htm1 hprev
        have hnext_B : z[t + 1]'ht1 = .B := getElem_of_getElem?_eq_some ht1 hnext
        have hpos_t : symPos k hk z t = symPos k hk z (t - 1) + 3 := by
          have := symPos_succ k hk htm1
          rw [show t - 1 + 1 = t by omega, hprev_B] at this
          simpa [sigma] using this
        have hpos_t1 : symPos k hk z t + 1 = symPos k hk z (t + 1) := by
          rw [symPos_succ k hk ht, hx]; simp [sigma, hlt]
        refine ⟨by omega, ?_, ?_⟩
        · rw [Nat.add_zero, show symPos k hk z t - 1 = symPos k hk z (t - 1) + 2 by omega,
              hget_at (t - 1) htm1 2 (by rw [hprev_B]; simp [sigma])]
          simp [hprev_B, sigma]
        · rw [Nat.add_zero, hpos_t1, show symPos k hk z (t + 1) = symPos k hk z (t + 1) + 0 by omega,
              hget_at (t + 1) ht1 0 (by rw [hnext_B]; simp [sigma])]
          simp [hnext_B, sigma]
      · simp at hd heq
  exact ⟨hne, hfirst, hlast, hno_AA, hno_BB, hbeta_flank, halpha_flank⟩

lemma validZ_sigmaIter_A (k : ℕ) (hk : 1 ≤ k) (t : ℕ) :
    ValidZ k hk (sigmaIter k hk t [.A]) := by
  induction t with
  | zero => exact validZ_singleton_A k hk
  | succ t ih => exact validZ_sigmaList ih

lemma validZ_sigmaIter_B (k : ℕ) (hk : 1 ≤ k) (t : ℕ) :
    ValidZ k hk (sigmaIter k hk t [.B]) := by
  have h : sigmaIter k hk t [.B] = (sigmaIter k hk t [.A]).map flipSym := by
    rw [← sigmaIter_map_flip]; rfl
  rw [h]; exact (validZ_sigmaIter_A k hk t).map_flip

/-- **Exact `expandWord` Parsing:** For `ValidZ` words `u` and `z`, any occurrence of
    `expandWord u` inside `expandWord z` aligns to a `Sym`-boundary of `z`. -/
theorem expandWord_infix_parse {k : ℕ} {hk : 1 ≤ k} {z u : List (Sym k)}
    (hz : ValidZ k hk z) (hu : ValidZ k hk u)
    {pre suf : List (ElemBlock k)}
    (h : pre ++ expandWord k hk u ++ suf = expandWord k hk z) :
    ∃ t ≤ z.length, pre.length = (expandWord k hk (z.take t)).length ∧
      (z.drop t).take u.length = u := by
  have hlocate : ∀ {w : List (Sym k)} {i : ℕ}, i < (expandWord k hk w).length →
      ∃ (t : ℕ) (ht : t < w.length) (d : ℕ) (hd : d < (expandSym k hk (w[t]'ht)).length),
        i = (expandWord k hk (w.take t)).length + d ∧
        (expandWord k hk w)[i]? = some ((expandSym k hk (w[t]'ht))[d]'hd) := by
    intro w
    induction w with
    | nil => intro i hi; simp [expandWord] at hi
    | cons x xs ih =>
      intro i hi
      simp only [expandWord, List.flatMap_cons, List.length_append] at hi
      by_cases h1 : i < (expandSym k hk x).length
      · refine ⟨0, by simp, i, h1, by simp [expandWord], ?_⟩
        simp only [expandWord, List.flatMap_cons, List.getElem?_append_left h1, List.getElem?_eq_getElem h1]
        rfl
      · rcases ih (show i - (expandSym k hk x).length < (expandWord k hk xs).length by
          unfold expandWord; omega) with ⟨t', ht', d, hd, hpos, hget⟩
        refine ⟨t' + 1, by simp; omega, d, hd, ?_, ?_⟩
        · simp only [expandWord, List.take_succ_cons, List.flatMap_cons, List.length_append] at hpos ⊢
          omega
        · simp only [expandWord, List.flatMap_cons, List.getElem?_append_right (by omega : (expandSym k hk x).length ≤ i)]
          exact hget
  have hget_at : ∀ (t : ℕ) (ht : t < z.length) (d : ℕ) (hd : d < (expandSym k hk (z[t]'ht)).length),
      (expandWord k hk z)[(expandWord k hk (z.take t)).length + d]? =
        some ((expandSym k hk (z[t]'ht))[d]'hd) :=
    fun t ht d hd => flatMap_getElem?_at (expandSym k hk) z ht hd
  have hu_pos : 0 < u.length := List.length_pos_iff_ne_nil.mpr hu.nonempty
  have hu_cons : u = u[0]'hu_pos :: u.drop 1 := by
    simpa [List.drop_zero] using List.drop_eq_getElem_cons hu_pos
  have heu_ge2 : 2 ≤ (expandWord k hk u).length := by
    conv_rhs => rw [hu_cons]
    simp only [expandWord, List.flatMap_cons, List.length_append]
    rcases hu.first_AB with ha | hb
    · have := getElem_of_getElem?_eq_some hu_pos ha; rw [this]; simp [expandSym]
    · have := getElem_of_getElem?_eq_some hu_pos hb; rw [this]; simp [expandSym]
  have hpre_lt : pre.length < (expandWord k hk z).length := by
    have hlen := congrArg List.length h
    simp only [List.length_append] at hlen; omega
  rcases hlocate hpre_lt with ⟨t₀, ht₀, d₀, hd₀, hpos₀, hg₀⟩
  have hu0_two : (expandWord k hk u)[0]? = (expandWord k hk u)[1]? ∧
      ((expandWord k hk u)[0]? = some (false, ⟨k - 1, by omega⟩) ∨
       (expandWord k hk u)[0]? = some (true, ⟨k - 1, by omega⟩)) := by
    conv_lhs => rw [hu_cons]
    conv_rhs => rw [hu_cons]
    simp only [expandWord, List.flatMap_cons]
    rcases hu.first_AB with ha | hb
    · have := getElem_of_getElem?_eq_some hu_pos ha; rw [this]; simp [expandSym]
    · have := getElem_of_getElem?_eq_some hu_pos hb; rw [this]; simp [expandSym]
  have hz0 : (expandWord k hk z)[pre.length]? = (expandWord k hk u)[0]? := by
    rw [← h, List.getElem?_append_left (by simp; omega), List.getElem?_append_right (le_refl _)]
    simp
  have hz1 : (expandWord k hk z)[pre.length + 1]? = (expandWord k hk u)[1]? := by
    rw [← h, List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by omega)]
    have : pre.length + 1 - pre.length = 1 := by omega
    simp [this]
  have hd₀_zero : d₀ = 0 := by
    by_contra hd_ne
    -- d₀ = 1 means z[t₀] is A or B (length 2), so pre.length + 1 is start of z[t₀ + 1]!
    have hside_ne : ∀ b₁ b₂ : ElemBlock k, b₁.1 ≠ b₂.1 → b₁ ≠ b₂ := fun _ _ h heq => h (congrArg Prod.fst heq)
    have hd1 : d₀ = 1 ∧ (expandSym k hk (z[t₀]'ht₀)).length = 2 := by
      cases hx : z[t₀]'ht₀ <;> simp [hx, expandSym] at hd₀ ⊢ <;> omega
    have ht₀1 : t₀ + 1 < z.length := by
      have hlen_ep : (expandWord k hk (z.take (t₀ + 1))).length =
          (expandWord k hk (z.take t₀)).length + (expandSym k hk (z[t₀]'ht₀)).length := by
        rw [List.take_succ_eq_append_getElem ht₀, expandWord_append, List.length_append]
        simp [expandWord]
      by_contra hge
      have htz : t₀ + 1 = z.length := by omega
      have hpre1 : pre.length + 1 = (expandWord k hk z).length := by
        rw [hpos₀, hd1.1]; have := hlen_ep; rw [htz, List.take_length] at this; omega
      rw [hpre1, List.getElem?_eq_none (le_refl _)] at hz1
      rcases hu0_two.2 with h' | h' <;> rw [hu0_two.1, ← hz1] at h' <;> simp at h'
    have hnext_pos : pre.length + 1 = (expandWord k hk (z.take (t₀ + 1))).length + 0 := by
      rw [List.take_succ_eq_append_getElem ht₀, expandWord_append, List.length_append]
      have hlen_s : (expandWord k hk [z[t₀]'ht₀]).length = 2 := by
        simp only [expandWord, List.flatMap_cons, List.flatMap_nil, List.append_nil]; exact hd1.2
      rw [hlen_s, Nat.add_zero]; omega
    have hg1 := hget_at (t₀ + 1) ht₀1 0 (by cases z[t₀ + 1]'ht₀1 <;> simp [expandSym])
    rw [← hnext_pos, hz1, ← hu0_two.1, ← hz0, hg₀] at hg1
    have heq := Option.some.inj hg1
    cases hx : z[t₀]'ht₀ with
    | A =>
      cases hy : z[t₀ + 1]'ht₀1 with
      | A => exact hz.no_AA t₀ ⟨by rw [List.getElem?_eq_getElem ht₀, hx], by rw [List.getElem?_eq_getElem ht₀1, hy]⟩
      | alpha j =>
        have := (hz.alpha_flank (t₀ + 1) j (by rw [List.getElem?_eq_getElem ht₀1, hy])).2.1
        simp only [Nat.add_sub_cancel, List.getElem?_eq_getElem ht₀, hx] at this; simp at this
      | B => simp [hx, hy, hd1.1, expandSym] at heq
      | beta j => simp [hx, hy, hd1.1, expandSym] at heq
    | B =>
      cases hy : z[t₀ + 1]'ht₀1 with
      | B => exact hz.no_BB t₀ ⟨by rw [List.getElem?_eq_getElem ht₀, hx], by rw [List.getElem?_eq_getElem ht₀1, hy]⟩
      | beta j =>
        have := (hz.beta_flank (t₀ + 1) j (by rw [List.getElem?_eq_getElem ht₀1, hy])).2.1
        simp only [Nat.add_sub_cancel, List.getElem?_eq_getElem ht₀, hx] at this; simp at this
      | A => simp [hx, hy, hd1.1, expandSym] at heq
      | alpha j => simp [hx, hy, hd1.1, expandSym] at heq
    | beta j => simp [hx, expandSym] at hd1
    | alpha j => simp [hx, expandSym] at hd1
  subst hd₀_zero
  rw [Nat.add_zero] at hpos₀
  -- Step 2: By induction on j ≤ u.length, z[t₀ + j] = u[j] and positions align!
  have hmatch : ∀ j, j ≤ u.length →
      (z.drop t₀).take j = u.take j ∧
      pre.length + (expandWord k hk (u.take j)).length = (expandWord k hk (z.take (t₀ + j))).length := by
    intro j
    induction j with
    | zero => intro _; simp [expandWord, hpos₀]
    | succ m ih =>
      intro hm
      rcases ih (by omega) with ⟨htake_m, hpos_m⟩
      have hm_lt : m < u.length := by omega
      have hpos_lt : (expandWord k hk (z.take (t₀ + m))).length < (expandWord k hk z).length := by
        have hlen := congrArg List.length h
        have h1 : (expandWord k hk (u.take m)).length < (expandWord k hk u).length := by
          have hsp : u = u.take m ++ [u[m]'hm_lt] ++ u.drop (m + 1) := by
            rw [← List.take_succ_eq_append_getElem hm_lt, List.take_append_drop]
          conv_rhs => rw [hsp, expandWord_append, expandWord_append]
          simp only [expandWord, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append]
          have : 0 < (expandSym k hk (u[m]'hm_lt)).length := by cases u[m]'hm_lt <;> simp [expandSym]
          omega
        simp only [List.length_append] at hlen; omega
      have htm_lt : t₀ + m < z.length := by
        by_contra hge
        have : z.take (t₀ + m) = z := List.take_of_length_le (by omega)
        rw [this] at hpos_lt; exact lt_irrefl _ hpos_lt
      have hget_u_at : ∀ m' (hm' : m' < u.length) d' (hd' : d' < (expandSym k hk (u[m']'hm')).length),
          (expandWord k hk z)[pre.length + ((expandWord k hk (u.take m')).length + d')]? =
            some ((expandSym k hk (u[m']'hm'))[d']'hd') := by
        intro m' hm' d' hd'
        rw [← h, List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
            Nat.add_sub_cancel_left]
        have hlt_u : (expandWord k hk (u.take m')).length + d' < (expandWord k hk u).length := by
          have hsp : u = u.take m' ++ [u[m']'hm'] ++ u.drop (m' + 1) := by
            rw [← List.take_succ_eq_append_getElem hm', List.take_append_drop]
          conv_rhs => rw [hsp, expandWord_append, expandWord_append]
          simp only [expandWord, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append]
          omega
        rw [List.getElem?_append_left hlt_u]
        exact flatMap_getElem?_at (expandSym k hk) u hm' hd'
      have hget_u0 := hget_u_at m hm_lt 0 (by cases u[m]'hm_lt <;> simp [expandSym])
      rw [Nat.add_zero, hpos_m] at hget_u0
      have hget_z0 := hget_at (t₀ + m) htm_lt 0 (by cases z[t₀ + m]'htm_lt <;> simp [expandSym])
      rw [Nat.add_zero, hget_u0] at hget_z0
      have hb0_eq := Option.some.inj hget_z0
      have hsym_eq : z[t₀ + m]'htm_lt = u[m]'hm_lt := by
        cases hzx : z[t₀ + m]'htm_lt with
        | A =>
          cases hux : u[m]'hm_lt with
          | A => rfl
          | B => simp [hzx, hux, expandSym] at hb0_eq
          | beta j => simp [hzx, hux, expandSym] at hb0_eq
          | alpha j =>
            exfalso
            have hfl := (hu.alpha_flank m j (by rw [List.getElem?_eq_getElem hm_lt, hux])).2.2
            have hm1 : m + 1 < u.length := by
              by_contra hge; rw [List.getElem?_eq_none (by omega)] at hfl; simp at hfl
            have hu1 : u[m + 1]'hm1 = .B := getElem_of_getElem?_eq_some hm1 hfl
            have hg_z1 := hget_at (t₀ + m) htm_lt 1 (by rw [hzx]; simp [expandSym])
            have hstep_u : (expandWord k hk (u.take (m + 1))).length =
                (expandWord k hk (u.take m)).length + 1 := by
              rw [List.take_succ_eq_append_getElem hm_lt, expandWord_append, List.length_append]
              simp [expandWord, hux, expandSym]
            have hg_u1 := hget_u_at (m + 1) hm1 0 (by rw [hu1]; simp [expandSym])
            rw [Nat.add_zero, hstep_u, ← Nat.add_assoc, hpos_m] at hg_u1
            rw [hg_u1] at hg_z1; simp [hzx, hu1, expandSym] at hg_z1
        | B =>
          cases hux : u[m]'hm_lt with
          | B => rfl
          | A => simp [hzx, hux, expandSym] at hb0_eq
          | alpha j => simp [hzx, hux, expandSym] at hb0_eq
          | beta j =>
            exfalso
            have hfl := (hu.beta_flank m j (by rw [List.getElem?_eq_getElem hm_lt, hux])).2.2
            have hm1 : m + 1 < u.length := by
              by_contra hge; rw [List.getElem?_eq_none (by omega)] at hfl; simp at hfl
            have hu1 : u[m + 1]'hm1 = .A := getElem_of_getElem?_eq_some hm1 hfl
            have hg_z1 := hget_at (t₀ + m) htm_lt 1 (by rw [hzx]; simp [expandSym])
            have hstep_u : (expandWord k hk (u.take (m + 1))).length =
                (expandWord k hk (u.take m)).length + 1 := by
              rw [List.take_succ_eq_append_getElem hm_lt, expandWord_append, List.length_append]
              simp [expandWord, hux, expandSym]
            have hg_u1 := hget_u_at (m + 1) hm1 0 (by rw [hu1]; simp [expandSym])
            rw [Nat.add_zero, hstep_u, ← Nat.add_assoc, hpos_m] at hg_u1
            rw [hg_u1] at hg_z1; simp [hzx, hu1, expandSym] at hg_z1
        | alpha j =>
          cases hux : u[m]'hm_lt with
          | alpha j' => simp [hzx, hux, expandSym] at hb0_eq; rw [hb0_eq]
          | B => simp [hzx, hux, expandSym] at hb0_eq
          | beta j' => simp [hzx, hux, expandSym] at hb0_eq
          | A =>
            exfalso
            have hfl := (hz.alpha_flank (t₀ + m) j (by rw [List.getElem?_eq_getElem htm_lt, hzx])).2.2
            have htm1 : t₀ + m + 1 < z.length := by
              by_contra hge; rw [List.getElem?_eq_none (by omega)] at hfl; simp at hfl
            have hz1' : z[t₀ + m + 1]'htm1 = .B := getElem_of_getElem?_eq_some htm1 hfl
            have hg_z1 := hget_at (t₀ + m + 1) htm1 0 (by rw [hz1']; simp [expandSym])
            have hstep_z : (expandWord k hk (z.take (t₀ + m + 1))).length =
                (expandWord k hk (z.take (t₀ + m))).length + 1 := by
              rw [List.take_succ_eq_append_getElem htm_lt, expandWord_append, List.length_append]
              simp [expandWord, hzx, expandSym]
            rw [Nat.add_zero, hstep_z] at hg_z1
            have hg_u1 := hget_u_at m hm_lt 1 (by rw [hux]; simp [expandSym])
            rw [← Nat.add_assoc, hpos_m] at hg_u1
            rw [hg_u1] at hg_z1; simp [hz1', hux, expandSym] at hg_z1
        | beta j =>
          cases hux : u[m]'hm_lt with
          | beta j' => simp [hzx, hux, expandSym] at hb0_eq; rw [hb0_eq]
          | A => simp [hzx, hux, expandSym] at hb0_eq
          | alpha j' => simp [hzx, hux, expandSym] at hb0_eq
          | B =>
            exfalso
            have hfl := (hz.beta_flank (t₀ + m) j (by rw [List.getElem?_eq_getElem htm_lt, hzx])).2.2
            have htm1 : t₀ + m + 1 < z.length := by
              by_contra hge; rw [List.getElem?_eq_none (by omega)] at hfl; simp at hfl
            have hz1' : z[t₀ + m + 1]'htm1 = .A := getElem_of_getElem?_eq_some htm1 hfl
            have hg_z1 := hget_at (t₀ + m + 1) htm1 0 (by rw [hz1']; simp [expandSym])
            have hstep_z : (expandWord k hk (z.take (t₀ + m + 1))).length =
                (expandWord k hk (z.take (t₀ + m))).length + 1 := by
              rw [List.take_succ_eq_append_getElem htm_lt, expandWord_append, List.length_append]
              simp [expandWord, hzx, expandSym]
            rw [Nat.add_zero, hstep_z] at hg_z1
            have hg_u1 := hget_u_at m hm_lt 1 (by rw [hux]; simp [expandSym])
            rw [← Nat.add_assoc, hpos_m] at hg_u1
            rw [hg_u1] at hg_z1; simp [hz1', hux, expandSym] at hg_z1
      refine ⟨?_, ?_⟩
      · rw [List.take_succ_eq_append_getElem hm_lt,
            List.take_succ_eq_append_getElem (by simp; omega : m < (z.drop t₀).length),
            htake_m, List.getElem_drop, hsym_eq]
      · rw [List.take_succ_eq_append_getElem hm_lt,
            show t₀ + (m + 1) = (t₀ + m) + 1 by omega,
            List.take_succ_eq_append_getElem htm_lt,
            expandWord_append, expandWord_append, List.length_append, List.length_append, hsym_eq]
        omega
  rcases hmatch u.length (le_refl _) with ⟨htake_full, _⟩
  exact ⟨t₀, by omega, hpos₀, by simpa using htake_full⟩

/-- **Exact `σ_k` Infix Parsing (`sigmaList_infix_parse`):** For `ValidZ` words `u` and `z`,
    any occurrence of `sigmaList u` inside `sigmaList z` aligns to a `σ_k`-boundary of `z`
    with matching preimage `(z.drop t).take u.length = u`. -/
theorem sigmaList_infix_parse {k : ℕ} {hk : 1 ≤ k} {z u : List (Sym k)}
    (hz : ValidZ k hk z) (hu : ValidZ k hk u)
    {pre suf : List (Sym k)}
    (h : pre ++ sigmaList k hk u ++ suf = sigmaList k hk z) :
    ∃ t ≤ z.length, pre.length = symPos k hk z t ∧ (z.drop t).take u.length = u := by
  have hget_at : ∀ (t : ℕ) (ht : t < z.length) (d : ℕ) (hd : d < (sigma k hk (z[t]'ht)).length),
      (sigmaList k hk z)[symPos k hk z t + d]? = some ((sigma k hk (z[t]'ht))[d]'hd) :=
    fun t ht d hd => flatMap_getElem?_at (sigma k hk) z ht hd
  have hu_pos : 0 < u.length := List.length_pos_iff_ne_nil.mpr hu.nonempty
  have hu_cons : u = u[0]'hu_pos :: u.drop 1 := by
    simpa [List.drop_zero] using List.drop_eq_getElem_cons hu_pos
  have hsu_len : 3 ≤ (sigmaList k hk u).length := by
    conv_rhs => rw [hu_cons]
    simp only [sigmaList, List.flatMap_cons, List.length_append]
    rcases hu.first_AB with ha | hb
    · have := getElem_of_getElem?_eq_some hu_pos ha; rw [this]; simp [sigma]
    · have := getElem_of_getElem?_eq_some hu_pos hb; rw [this]; simp [sigma]
  have hpre1_lt : pre.length + 1 < (sigmaList k hk z).length := by
    have := congrArg List.length h; simp only [List.length_append] at this; omega
  rcases sigmaList_locate k hk z hpre1_lt with ⟨t₀, ht₀, d₀, hd₀, hpos1, hg1⟩
  have hsu1 : (sigmaList k hk z)[pre.length + 1]? =
      some (if u[0]'hu_pos = .A then Sym.beta ⟨0, hk⟩ else Sym.alpha ⟨0, hk⟩) := by
    rw [← h, List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by omega)]
    have hsub1 : pre.length + 1 - pre.length = 1 := by omega
    rw [hsub1]
    have hrew : (sigmaList k hk u)[1]? =
        some (if u[0]'hu_pos = .A then Sym.beta ⟨0, hk⟩ else Sym.alpha ⟨0, hk⟩) := by
      conv_lhs => rw [hu_cons]
      simp only [sigmaList, List.flatMap_cons]
      rcases hu.first_AB with ha | hb
      · have := getElem_of_getElem?_eq_some hu_pos ha; simp [this, sigma]
      · have := getElem_of_getElem?_eq_some hu_pos hb; simp [this, sigma]
    exact hrew
  rw [hsu1] at hg1
  have hd₀_eq : d₀ = 1 := by
    have heq := Option.some.inj hg1
    cases hx : z[t₀]'ht₀ with
    | A =>
      simp only [hx, sigma, List.length_cons, List.length_nil] at hd₀ heq
      rcases (show d₀ = 0 ∨ d₀ = 1 ∨ d₀ = 2 by omega) with rfl | rfl | rfl
      · split_ifs at heq <;> simp at heq
      · rfl
      · split_ifs at heq <;> simp at heq
    | B =>
      simp only [hx, sigma, List.length_cons, List.length_nil] at hd₀ heq
      rcases (show d₀ = 0 ∨ d₀ = 1 ∨ d₀ = 2 by omega) with rfl | rfl | rfl
      · split_ifs at heq <;> simp at heq
      · rfl
      · split_ifs at heq <;> simp at heq
    | beta j =>
      simp only [hx, sigma] at hd₀ heq
      by_cases hlt : j.val + 1 < k <;> simp [hlt] at hd₀ heq
      · have hd0 : d₀ = 0 := by omega
        subst hd0; split_ifs at heq <;> simp at heq
      · have hd0 : d₀ = 0 := by omega
        subst hd0; split_ifs at heq <;> simp at heq
    | alpha j =>
      simp only [hx, sigma] at hd₀ heq
      by_cases hlt : j.val + 1 < k <;> simp [hlt] at hd₀ heq
      · have hd0 : d₀ = 0 := by omega
        subst hd0; split_ifs at heq <;> simp at heq
      · have hd0 : d₀ = 0 := by omega
        subst hd0; split_ifs at heq <;> simp at heq
  have hpos₀ : pre.length = symPos k hk z t₀ := by omega
  -- Step 2: By induction on j ≤ u.length, z[t₀ + j] = u[j] and symPos aligns!
  have hmatch : ∀ j, j ≤ u.length →
      (z.drop t₀).take j = u.take j ∧
      pre.length + (sigmaList k hk (u.take j)).length = symPos k hk z (t₀ + j) := by
    intro j
    induction j with
    | zero => intro _; simp [sigmaList, hpos₀]
    | succ m ih =>
      intro hm
      rcases ih (by omega) with ⟨htake_m, hpos_m⟩
      have hm_lt : m < u.length := by omega
      have hpos_lt : symPos k hk z (t₀ + m) < (sigmaList k hk z).length := by
        have hlen := congrArg List.length h
        have h1 : (sigmaList k hk (u.take m)).length < (sigmaList k hk u).length := by
          have hsp : u = u.take m ++ [u[m]'hm_lt] ++ u.drop (m + 1) := by
            rw [← List.take_succ_eq_append_getElem hm_lt, List.take_append_drop]
          conv_rhs => rw [hsp, sigmaList_append, sigmaList_append]
          simp only [sigmaList, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append]
          have := sigma_length_pos k hk (u[m]'hm_lt); omega
        simp only [List.length_append] at hlen; omega
      have htm_lt : t₀ + m < z.length := by
        by_contra hge
        have : symPos k hk z (t₀ + m) = (sigmaList k hk z).length := by
          unfold symPos; rw [List.take_of_length_le (by omega)]
        omega
      have hget_u0 : (sigmaList k hk z)[symPos k hk z (t₀ + m)]? =
          some ((sigma k hk (u[m]'hm_lt))[0]'(sigma_length_pos k hk _)) := by
        rw [← hpos_m, ← h, List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _)]
        simp only [Nat.add_sub_cancel_left]
        rw [List.getElem?_append_left (by
          have h1 : (sigmaList k hk (u.take m)).length < (sigmaList k hk u).length := by
            have hsp : u = u.take m ++ [u[m]'hm_lt] ++ u.drop (m + 1) := by
              rw [← List.take_succ_eq_append_getElem hm_lt, List.take_append_drop]
            conv_rhs => rw [hsp, sigmaList_append, sigmaList_append]
            simp only [sigmaList, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append]
            have := sigma_length_pos k hk (u[m]'hm_lt); omega
          exact h1)]
        simpa [sigmaList] using flatMap_getElem?_at (sigma k hk) u hm_lt (d := 0) (sigma_length_pos k hk _)
      have hget_z0 := hget_at (t₀ + m) htm_lt 0 (sigma_length_pos k hk _)
      rw [Nat.add_zero, hget_u0] at hget_z0
      have hs0_eq := Option.some.inj hget_z0
      have hget_u_at : ∀ m' (hm' : m' < u.length) d' (hd' : d' < (sigma k hk (u[m']'hm')).length),
          (sigmaList k hk z)[pre.length + ((sigmaList k hk (u.take m')).length + d')]? =
            some ((sigma k hk (u[m']'hm'))[d']'hd') := by
        intro m' hm' d' hd'
        rw [← h, List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
            Nat.add_sub_cancel_left]
        have hlt_u : (sigmaList k hk (u.take m')).length + d' < (sigmaList k hk u).length := by
          have hsp : u = u.take m' ++ [u[m']'hm'] ++ u.drop (m' + 1) := by
            rw [← List.take_succ_eq_append_getElem hm', List.take_append_drop]
          conv_rhs => rw [hsp, sigmaList_append, sigmaList_append]
          simp only [sigmaList, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append]
          omega
        rw [List.getElem?_append_left hlt_u]
        exact flatMap_getElem?_at (sigma k hk) u hm' hd'
      have hsym_eq : z[t₀ + m]'htm_lt = u[m]'hm_lt := by
        cases hzx : z[t₀ + m]'htm_lt with
        | A =>
          cases hux : u[m]'hm_lt with
          | A => rfl
          | B => simp [hzx, hux, sigma] at hs0_eq
          | beta j => simp [hzx, hux, sigma] at hs0_eq; split_ifs at hs0_eq <;> simp at hs0_eq
          | alpha j =>
            exfalso
            have hfl := (hu.alpha_flank m j (by rw [List.getElem?_eq_getElem hm_lt, hux])).2.2
            have hm1 : m + 1 < u.length := by
              by_contra hge; rw [List.getElem?_eq_none (by omega)] at hfl; simp at hfl
            have hu1 : u[m + 1]'hm1 = .B := getElem_of_getElem?_eq_some hm1 hfl
            have hj_last : ¬ (j.val + 1 < k) := by
              intro hlt; simp [hzx, hux, sigma, hlt] at hs0_eq
            have hg_z1 := hget_at (t₀ + m) htm_lt 1 (by rw [hzx]; simp [sigma])
            have hstep_u : (sigmaList k hk (u.take (m + 1))).length =
                (sigmaList k hk (u.take m)).length + 1 := by
              rw [List.take_succ_eq_append_getElem hm_lt, sigmaList_append, List.length_append]
              simp [sigmaList, hux, sigma, hj_last]
            have hg_u1 := hget_u_at (m + 1) hm1 0 (by rw [hu1]; simp [sigma])
            rw [Nat.add_zero, hstep_u, ← Nat.add_assoc, hpos_m] at hg_u1
            rw [hg_u1] at hg_z1; simp [hzx, hu1, sigma] at hg_z1
        | B =>
          cases hux : u[m]'hm_lt with
          | B => rfl
          | A => simp [hzx, hux, sigma] at hs0_eq
          | alpha j => simp [hzx, hux, sigma] at hs0_eq; split_ifs at hs0_eq <;> simp at hs0_eq
          | beta j =>
            exfalso
            have hfl := (hu.beta_flank m j (by rw [List.getElem?_eq_getElem hm_lt, hux])).2.2
            have hm1 : m + 1 < u.length := by
              by_contra hge; rw [List.getElem?_eq_none (by omega)] at hfl; simp at hfl
            have hu1 : u[m + 1]'hm1 = .A := getElem_of_getElem?_eq_some hm1 hfl
            have hj_last : ¬ (j.val + 1 < k) := by
              intro hlt; simp [hzx, hux, sigma, hlt] at hs0_eq
            have hg_z1 := hget_at (t₀ + m) htm_lt 1 (by rw [hzx]; simp [sigma])
            have hstep_u : (sigmaList k hk (u.take (m + 1))).length =
                (sigmaList k hk (u.take m)).length + 1 := by
              rw [List.take_succ_eq_append_getElem hm_lt, sigmaList_append, List.length_append]
              simp [sigmaList, hux, sigma, hj_last]
            have hg_u1 := hget_u_at (m + 1) hm1 0 (by rw [hu1]; simp [sigma])
            rw [Nat.add_zero, hstep_u, ← Nat.add_assoc, hpos_m] at hg_u1
            rw [hg_u1] at hg_z1; simp [hzx, hu1, sigma] at hg_z1
        | alpha j =>
          cases hux : u[m]'hm_lt with
          | B => simp [hzx, hux, sigma] at hs0_eq; split_ifs at hs0_eq <;> simp at hs0_eq
          | beta j' =>
            simp only [hzx, hux, sigma] at hs0_eq
            by_cases h1 : j.val + 1 < k <;> by_cases h2 : j'.val + 1 < k <;> simp [h1, h2] at hs0_eq
          | alpha j' =>
            simp only [hzx, hux, sigma] at hs0_eq
            by_cases h1 : j.val + 1 < k <;> by_cases h2 : j'.val + 1 < k <;> simp [h1, h2] at hs0_eq
            · congr 1; apply Fin.ext; omega
            · congr 1; apply Fin.ext; omega
          | A =>
            exfalso
            have hj_last : ¬ (j.val + 1 < k) := by
              intro hlt; simp [hzx, hux, sigma, hlt] at hs0_eq
            have hfl := (hz.alpha_flank (t₀ + m) j (by rw [List.getElem?_eq_getElem htm_lt, hzx])).2.2
            have htm1 : t₀ + m + 1 < z.length := by
              by_contra hge; rw [List.getElem?_eq_none (by omega)] at hfl; simp at hfl
            have hz1' : z[t₀ + m + 1]'htm1 = .B := getElem_of_getElem?_eq_some htm1 hfl
            have hg_z1 := hget_at (t₀ + m + 1) htm1 0 (by rw [hz1']; simp [sigma])
            have hstep_z : symPos k hk z (t₀ + m + 1) = symPos k hk z (t₀ + m) + 1 := by
              rw [symPos_succ k hk htm_lt, hzx]; simp [sigma, hj_last]
            rw [Nat.add_zero, hstep_z] at hg_z1
            have hg_u1 := hget_u_at m hm_lt 1 (by rw [hux]; simp [sigma])
            rw [← Nat.add_assoc, hpos_m] at hg_u1
            rw [hg_u1] at hg_z1; simp [hz1', hux, sigma] at hg_z1
        | beta j =>
          cases hux : u[m]'hm_lt with
          | A => simp [hzx, hux, sigma] at hs0_eq; split_ifs at hs0_eq <;> simp at hs0_eq
          | alpha j' =>
            simp only [hzx, hux, sigma] at hs0_eq
            by_cases h1 : j.val + 1 < k <;> by_cases h2 : j'.val + 1 < k <;> simp [h1, h2] at hs0_eq
          | beta j' =>
            simp only [hzx, hux, sigma] at hs0_eq
            by_cases h1 : j.val + 1 < k <;> by_cases h2 : j'.val + 1 < k <;> simp [h1, h2] at hs0_eq
            · congr 1; apply Fin.ext; omega
            · congr 1; apply Fin.ext; omega
          | B =>
            exfalso
            have hj_last : ¬ (j.val + 1 < k) := by
              intro hlt; simp [hzx, hux, sigma, hlt] at hs0_eq
            have hfl := (hz.beta_flank (t₀ + m) j (by rw [List.getElem?_eq_getElem htm_lt, hzx])).2.2
            have htm1 : t₀ + m + 1 < z.length := by
              by_contra hge; rw [List.getElem?_eq_none (by omega)] at hfl; simp at hfl
            have hz1' : z[t₀ + m + 1]'htm1 = .A := getElem_of_getElem?_eq_some htm1 hfl
            have hg_z1 := hget_at (t₀ + m + 1) htm1 0 (by rw [hz1']; simp [sigma])
            have hstep_z : symPos k hk z (t₀ + m + 1) = symPos k hk z (t₀ + m) + 1 := by
              rw [symPos_succ k hk htm_lt, hzx]; simp [sigma, hj_last]
            rw [Nat.add_zero, hstep_z] at hg_z1
            have hg_u1 := hget_u_at m hm_lt 1 (by rw [hux]; simp [sigma])
            rw [← Nat.add_assoc, hpos_m] at hg_u1
            rw [hg_u1] at hg_z1; simp [hz1', hux, sigma] at hg_z1
      refine ⟨?_, ?_⟩
      · rw [List.take_succ_eq_append_getElem hm_lt,
            List.take_succ_eq_append_getElem (by simp; omega : m < (z.drop t₀).length),
            htake_m, List.getElem_drop, hsym_eq]
      · rw [List.take_succ_eq_append_getElem hm_lt,
            show t₀ + (m + 1) = (t₀ + m) + 1 by omega,
            symPos_succ k hk htm_lt, sigmaList_append, List.length_append, hsym_eq]
        have hlen1 : (sigmaList k hk [u[m]'hm_lt]).length = (sigma k hk (u[m]'hm_lt)).length := by
          simp [sigmaList]
        rw [hlen1]; omega
  rcases hmatch u.length (le_refl _) with ⟨htake_full, _⟩
  exact ⟨t₀, by omega, hpos₀, by simpa using htake_full⟩

/-- Iterated `σ_k` infix parsing. -/
theorem sigmaIter_infix_parse {k : ℕ} {hk : 1 ≤ k} (d : ℕ) {z u : List (Sym k)}
    (hz : ValidZ k hk z) (hu : ValidZ k hk u)
    {pre suf : List (Sym k)}
    (h : pre ++ sigmaIter k hk d u ++ suf = sigmaIter k hk d z) :
    ∃ t ≤ z.length, pre.length = (sigmaIter k hk d (z.take t)).length ∧
      (z.drop t).take u.length = u := by
  induction d generalizing pre suf with
  | zero =>
    simp only [sigmaIter] at h ⊢
    have hpre_le : pre.length ≤ z.length := by
      have := congrArg List.length h; simp only [List.length_append] at this; omega
    refine ⟨pre.length, hpre_le, by simp [List.length_take_of_le hpre_le], ?_⟩
    have h1 := congrArg (fun l => (l.drop pre.length).take u.length) h
    rw [List.append_assoc, List.drop_left, List.take_left] at h1
    exact h1.symm
  | succ m ih =>
    simp only [sigmaIter] at h
    have hvalid_iter : ∀ (n : ℕ) {w : List (Sym k)}, ValidZ k hk w → ValidZ k hk (sigmaIter k hk n w) := by
      intro n w hw
      induction n with
      | zero => exact hw
      | succ j ihj => exact validZ_sigmaList ihj
    have hz' : ValidZ k hk (sigmaIter k hk m z) := hvalid_iter m hz
    have hu' : ValidZ k hk (sigmaIter k hk m u) := hvalid_iter m hu
    rcases sigmaList_infix_parse hz' hu' h with ⟨t', ht', hpos', htake'⟩
    have hsp : (sigmaIter k hk m z).take t' ++ sigmaIter k hk m u ++
        (sigmaIter k hk m z).drop (t' + (sigmaIter k hk m u).length) = sigmaIter k hk m z := by
      calc (sigmaIter k hk m z).take t' ++ sigmaIter k hk m u ++
            (sigmaIter k hk m z).drop (t' + (sigmaIter k hk m u).length)
          = (sigmaIter k hk m z).take t' ++ ((sigmaIter k hk m z).drop t').take (sigmaIter k hk m u).length ++
            (sigmaIter k hk m z).drop (t' + (sigmaIter k hk m u).length) := by rw [htake']
        _ = (sigmaIter k hk m z).take (t' + (sigmaIter k hk m u).length) ++
            (sigmaIter k hk m z).drop (t' + (sigmaIter k hk m u).length) := by rw [List.take_add]
        _ = sigmaIter k hk m z := List.take_append_drop _ _
    rcases ih hsp with ⟨t, ht, hlen_t, htake_t⟩
    have ht'_eq : t' = (sigmaIter k hk m (z.take t)).length := by
      rw [← hlen_t, List.length_take_of_le ht']
    have htake_eq : (sigmaIter k hk m z).take t' = sigmaIter k hk m (z.take t) := by
      have hpre : sigmaIter k hk m (z.take t) <+: sigmaIter k hk m z := by
        refine ⟨sigmaIter k hk m (z.drop t), ?_⟩
        rw [← sigmaIter_append, List.take_append_drop]
      rcases hpre with ⟨rest, hrest⟩
      conv_lhs => rw [← hrest, ht'_eq, List.take_left]
    refine ⟨t, ht, ?_, htake_t⟩
    rw [hpos']; unfold symPos; rw [htake_eq]; rfl

/-! ### Facts L1, L2, and `σ_k^{2k+1}(A)` Invariants -/

/-- For `t ≤ 2k`, `alpha ⟨k - 1, _⟩` does not occur in `sigmaIter k hk t [.A]`.
    More generally, every `beta j` in `Z t` has `j < t`, `B` requires `t ≥ k + 1`,
    and every `alpha j` in `Z t` has `j + k + 2 ≤ t`. -/
lemma sigmaIter_A_mem_bounds (k : ℕ) (hk : 1 ≤ k) (t : ℕ) :
    (∀ j, Sym.beta j ∈ sigmaIter k hk t [.A] → j.val < t) ∧
    (Sym.B ∈ sigmaIter k hk t [.A] → k + 1 ≤ t) ∧
    (∀ j, Sym.alpha j ∈ sigmaIter k hk t [.A] → j.val + k + 2 ≤ t) := by
  induction t with
  | zero =>
    refine ⟨fun j h => by simp [sigmaIter] at h,
            fun h => by simp [sigmaIter] at h,
            fun j h => by simp [sigmaIter] at h⟩
  | succ m ih =>
    rcases ih with ⟨ihb, ihB, iha⟩
    refine ⟨?_, ?_, ?_⟩
    · intro j hmem
      simp only [sigmaIter, sigmaList, List.mem_flatMap] at hmem
      rcases hmem with ⟨x, hx, hxj⟩
      cases x with
      | A => simp [sigma] at hxj; rw [hxj]; simp
      | B => simp [sigma] at hxj
      | alpha j' => simp [sigma] at hxj; split_ifs at hxj <;> simp at hxj
      | beta j' =>
        simp [sigma] at hxj
        split_ifs at hxj with hlt
        · simp at hxj
          have hval : j.val = j'.val + 1 := by rw [hxj]
          have := ihb j' hx; omega
        · simp at hxj
    · intro hmem
      simp only [sigmaIter, sigmaList, List.mem_flatMap] at hmem
      rcases hmem with ⟨x, hx, hxj⟩
      cases x with
      | A => simp [sigma] at hxj
      | B => have := ihB hx; omega
      | alpha j' => simp [sigma] at hxj; split_ifs at hxj <;> simp at hxj
      | beta j' =>
        simp [sigma] at hxj
        split_ifs at hxj with hlt
        · simp at hxj
        · have := ihb j' hx; omega
    · intro j hmem
      simp only [sigmaIter, sigmaList, List.mem_flatMap] at hmem
      rcases hmem with ⟨x, hx, hxj⟩
      cases x with
      | A => simp [sigma] at hxj
      | B =>
        simp [sigma] at hxj
        have hval : j.val = 0 := by rw [hxj]
        have := ihB hx; omega
      | beta j' => simp [sigma] at hxj; split_ifs at hxj <;> simp at hxj
      | alpha j' =>
        simp [sigma] at hxj
        split_ifs at hxj with hlt
        · simp at hxj
          have hval : j.val = j'.val + 1 := by rw [hxj]
          have := iha j' hx; omega
        · simp at hxj

/-- **Fact L2:** In `sigmaIter k hk j [.A]` (`j ≤ k`), every `Q`-side symbol is `beta i` with `i < j`. -/
lemma sigmaIter_A_Q_level_lt (k : ℕ) (hk : 1 ≤ k) {j : ℕ} (hj : j ≤ k) :
    Sym.B ∉ sigmaIter k hk j [.A] ∧
    ∀ i, Sym.beta i ∈ sigmaIter k hk j [.A] → i.val < j := by
  have hb := sigmaIter_A_mem_bounds k hk j
  exact ⟨fun h => by have := hb.2.1 h; omega, hb.1⟩

/-- In `sigmaIter k hk t [.A]` (`1 ≤ t ≤ 2*k + 1`), every `.A` is part of `[.A, .beta 0, .A]`,
    i.e., either followed by `[.beta 0, .A]` or preceded by `[.A, .beta 0]`. -/
lemma sigmaIter_A_every_A_in_A_beta0_A (k : ℕ) (hk : 1 ≤ k) {t : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ 2 * k + 1)
    {i : ℕ} (hi : (sigmaIter k hk t [.A])[i]? = some .A) :
    ((sigmaIter k hk t [.A])[i + 1]? = some (.beta ⟨0, hk⟩) ∧
     (sigmaIter k hk t [.A])[i + 2]? = some .A) ∨
    (2 ≤ i ∧ (sigmaIter k hk t [.A])[i - 2]? = some .A ∧
     (sigmaIter k hk t [.A])[i - 1]? = some (.beta ⟨0, hk⟩)) := by
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
  simp only [sigmaIter] at hi ⊢
  set z := sigmaIter k hk m [.A]
  have hno_alast : ∀ j : Fin k, j.val + 1 = k → Sym.alpha j ∉ z := by
    intro j hj hmem
    have := (sigmaIter_A_mem_bounds k hk m).2.2 j hmem
    omega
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
    split_ifs at hd heq <;> simp at hd heq
  | alpha j =>
    simp only [hzp, sigma] at hd heq
    split_ifs at hd heq with hlt
    · simp at hd heq
    · exfalso
      exact hno_alast j (by omega) (hzp ▸ List.getElem_mem hp)

/-- **Fact L1:** In `sigmaIter k hk t [.A]`, every `beta j` (`j < k`) is flanked on BOTH sides
    by `sigmaIter k hk j [.A]`, and every `alpha j` is flanked on BOTH sides by `sigmaIter k hk j [.B]`. -/
lemma sigmaIter_A_flanking (k : ℕ) (hk : 1 ≤ k) (t : ℕ) :
    (∀ i j, (sigmaIter k hk t [.A])[i]? = some (.beta j) →
      let w := sigmaIter k hk j.val [.A]
      w.length ≤ i ∧
      ((sigmaIter k hk t [.A]).drop (i - w.length)).take w.length = w ∧
      ((sigmaIter k hk t [.A]).drop (i + 1)).take w.length = w) ∧
    (∀ i j, (sigmaIter k hk t [.A])[i]? = some (.alpha j) →
      let w := sigmaIter k hk j.val [.B]
      w.length ≤ i ∧
      ((sigmaIter k hk t [.A]).drop (i - w.length)).take w.length = w ∧
      ((sigmaIter k hk t [.A]).drop (i + 1)).take w.length = w) := by
  induction t with
  | zero =>
    exact ⟨fun i j h => by cases i <;> simp [sigmaIter] at h,
           fun i j h => by cases i <;> simp [sigmaIter] at h⟩
  | succ m ih =>
    set z := sigmaIter k hk m [.A]
    have hget_at : ∀ (p : ℕ) (hp : p < z.length) (d : ℕ) (hd : d < (sigma k hk (z[p]'hp)).length),
        (sigmaList k hk z)[symPos k hk z p + d]? = some ((sigma k hk (z[p]'hp))[d]'hd) :=
      fun p hp d hd => flatMap_getElem?_at (sigma k hk) z hp hd
    have hlift_slice : ∀ (a : ℕ) (u : List (Sym k)),
        (z.drop a).take u.length = u →
        ((sigmaList k hk z).drop (symPos k hk z a)).take (sigmaList k hk u).length = sigmaList k hk u := by
      intro a u hu
      have hsp : sigmaList k hk z = sigmaList k hk (z.take a) ++ sigmaList k hk u ++
          sigmaList k hk (z.drop (a + u.length)) := by
        have h1 : z = z.take a ++ u ++ z.drop (a + u.length) := by
          calc z = z.take (a + u.length) ++ z.drop (a + u.length) := (List.take_append_drop _ _).symm
            _ = z.take a ++ (z.drop a).take u.length ++ z.drop (a + u.length) := by rw [List.take_add]
            _ = z.take a ++ u ++ z.drop (a + u.length) := by rw [hu]
        conv_lhs => rw [h1]
        rw [sigmaList_append, sigmaList_append]
      unfold symPos
      rw [hsp, List.append_assoc, List.drop_left, List.take_left]
    constructor
    · intro i j hi
      simp only [sigmaIter] at hi ⊢
      change (sigmaList k hk z)[i]? = some (.beta j) at hi
      have hi_lt : i < (sigmaList k hk z).length := by
        by_contra hge; rw [List.getElem?_eq_none (by omega)] at hi; simp at hi
      rcases sigmaList_locate k hk z hi_lt with ⟨p, hp, d, hd, rfl, hg⟩
      rw [hg] at hi; have heq := Option.some.inj hi
      cases hzp : z[p]'hp with
      | A =>
        simp only [hzp, sigma, List.length_cons, List.length_nil] at hd heq
        have hd1 : d = 1 := by
          rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with rfl | rfl | rfl <;> simp at heq ⊢
        subst hd1
        have hj0 : j.val = 0 := by
          have := congrArg (fun s => match s with | Sym.beta a => a.val | _ => 0) heq
          simpa using this.symm
        simp only [hj0, sigmaIter, List.length_singleton]
        have hpos_le : symPos k hk z p + 3 ≤ (sigmaList k hk z).length := by
          have h1 := symPos_succ k hk hp; rw [hzp] at h1; simp [sigma] at h1
          have h2 : symPos k hk z (p + 1) ≤ (sigmaList k hk z).length := by
            rw [← symPos_last k hk z]
            by_cases he : p + 1 = z.length
            · rw [he]
            · exact (symPos_strictMono k hk z (by omega) (le_refl _)).le
          omega
        refine ⟨by omega, ?_, ?_⟩
        · apply List.ext_getElem
          · simp only [List.length_take, List.length_drop, List.length_singleton]; change min 1 ((sigmaList k hk z).length - _) = 1; omega
          · intro q hq1 hq2
            have hq0 : q = 0 := by simp at hq2; omega
            subst hq0
            apply getElem_of_getElem?_eq_some
            rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.add_zero]
            rw [show symPos k hk z p + 1 - 1 = symPos k hk z p + 0 by omega]
            simpa [hzp, sigma] using hget_at p hp 0 (by rw [hzp]; simp [sigma])
        · apply List.ext_getElem
          · simp only [List.length_take, List.length_drop, List.length_singleton]; change min 1 ((sigmaList k hk z).length - _) = 1; omega
          · intro q hq1 hq2
            have hq0 : q = 0 := by simp at hq2; omega
            subst hq0
            apply getElem_of_getElem?_eq_some
            rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.add_zero]
            rw [show symPos k hk z p + 1 + 1 = symPos k hk z p + 2 by omega]
            simpa [hzp, sigma] using hget_at p hp 2 (by rw [hzp]; simp [sigma])
      | B =>
        simp only [hzp, sigma, List.length_cons, List.length_nil] at hd heq
        rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with rfl | rfl | rfl <;> simp at heq
      | alpha j' =>
        simp only [hzp, sigma] at hd heq; split_ifs at hd heq <;> simp at hd heq
      | beta j' =>
        simp only [hzp, sigma] at hd heq
        split_ifs at hd heq with hlt
        · have hd0 : d = 0 := by simp at hd; omega
          subst hd0
          have hj_eq : j.val = j'.val + 1 := by
            have := congrArg (fun s => match s with | Sym.beta a => a.val | _ => 0) heq
            simpa using this.symm
          rcases ih.1 p j' (by rw [List.getElem?_eq_getElem hp, hzp]) with ⟨hw_le, hleft, hright⟩
          set w' := sigmaIter k hk j'.val [.A]
          have hw_eq : sigmaIter k hk j.val [.A] = sigmaList k hk w' := by
            rw [hj_eq]; rfl
          rw [hw_eq, Nat.add_zero]
          have hpos_left : symPos k hk z (p - w'.length) + (sigmaList k hk w').length = symPos k hk z p := by
            have hsp : z.take p = z.take (p - w'.length) ++ w' := by
              calc z.take p = z.take (p - w'.length + w'.length) := by congr 1; omega
                _ = z.take (p - w'.length) ++ (z.drop (p - w'.length)).take w'.length := List.take_add
                _ = z.take (p - w'.length) ++ w' := by rw [hleft]
            unfold symPos
            rw [hsp, sigmaList_append, List.length_append]
          have hpos_right : symPos k hk z p + 1 = symPos k hk z (p + 1) := by
            rw [symPos_succ k hk hp, hzp]; simp [sigma, hlt]
          refine ⟨by omega, ?_, ?_⟩
          · rw [show symPos k hk z p - (sigmaList k hk w').length = symPos k hk z (p - w'.length) by omega]
            exact hlift_slice (p - w'.length) w' hleft
          · rw [hpos_right]
            exact hlift_slice (p + 1) w' hright
        · simp at hd heq
    · intro i j hi
      simp only [sigmaIter] at hi ⊢
      change (sigmaList k hk z)[i]? = some (.alpha j) at hi
      have hi_lt : i < (sigmaList k hk z).length := by
        by_contra hge; rw [List.getElem?_eq_none (by omega)] at hi; simp at hi
      rcases sigmaList_locate k hk z hi_lt with ⟨p, hp, d, hd, rfl, hg⟩
      rw [hg] at hi; have heq := Option.some.inj hi
      cases hzp : z[p]'hp with
      | B =>
        simp only [hzp, sigma, List.length_cons, List.length_nil] at hd heq
        have hd1 : d = 1 := by
          rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with rfl | rfl | rfl <;> simp at heq ⊢
        subst hd1
        have hj0 : j.val = 0 := by
          have := congrArg (fun s => match s with | Sym.alpha a => a.val | _ => 0) heq
          simpa using this.symm
        simp only [hj0, sigmaIter, List.length_singleton]
        have hpos_le : symPos k hk z p + 3 ≤ (sigmaList k hk z).length := by
          have h1 := symPos_succ k hk hp; rw [hzp] at h1; simp [sigma] at h1
          have h2 : symPos k hk z (p + 1) ≤ (sigmaList k hk z).length := by
            rw [← symPos_last k hk z]
            by_cases he : p + 1 = z.length
            · rw [he]
            · exact (symPos_strictMono k hk z (by omega) (le_refl _)).le
          omega
        refine ⟨by omega, ?_, ?_⟩
        · apply List.ext_getElem
          · simp only [List.length_take, List.length_drop, List.length_singleton]; change min 1 ((sigmaList k hk z).length - _) = 1; omega
          · intro q hq1 hq2
            have hq0 : q = 0 := by simp at hq2; omega
            subst hq0
            apply getElem_of_getElem?_eq_some
            rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.add_zero]
            rw [show symPos k hk z p + 1 - 1 = symPos k hk z p + 0 by omega]
            simpa [hzp, sigma] using hget_at p hp 0 (by rw [hzp]; simp [sigma])
        · apply List.ext_getElem
          · simp only [List.length_take, List.length_drop, List.length_singleton]; change min 1 ((sigmaList k hk z).length - _) = 1; omega
          · intro q hq1 hq2
            have hq0 : q = 0 := by simp at hq2; omega
            subst hq0
            apply getElem_of_getElem?_eq_some
            rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.add_zero]
            rw [show symPos k hk z p + 1 + 1 = symPos k hk z p + 2 by omega]
            simpa [hzp, sigma] using hget_at p hp 2 (by rw [hzp]; simp [sigma])
      | A =>
        simp only [hzp, sigma, List.length_cons, List.length_nil] at hd heq
        rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with rfl | rfl | rfl <;> simp at heq
      | beta j' =>
        simp only [hzp, sigma] at hd heq; split_ifs at hd heq <;> simp at hd heq
      | alpha j' =>
        simp only [hzp, sigma] at hd heq
        split_ifs at hd heq with hlt
        · have hd0 : d = 0 := by simp at hd; omega
          subst hd0
          have hj_eq : j.val = j'.val + 1 := by
            have := congrArg (fun s => match s with | Sym.alpha a => a.val | _ => 0) heq
            simpa using this.symm
          rcases ih.2 p j' (by rw [List.getElem?_eq_getElem hp, hzp]) with ⟨hw_le, hleft, hright⟩
          set w' := sigmaIter k hk j'.val [.B]
          have hw_eq : sigmaIter k hk j.val [.B] = sigmaList k hk w' := by
            rw [hj_eq]; rfl
          rw [hw_eq, Nat.add_zero]
          have hpos_left : symPos k hk z (p - w'.length) + (sigmaList k hk w').length = symPos k hk z p := by
            have hsp : z.take p = z.take (p - w'.length) ++ w' := by
              calc z.take p = z.take (p - w'.length + w'.length) := by congr 1; omega
                _ = z.take (p - w'.length) ++ (z.drop (p - w'.length)).take w'.length := List.take_add
                _ = z.take (p - w'.length) ++ w' := by rw [hleft]
            unfold symPos
            rw [hsp, sigmaList_append, List.length_append]
          have hpos_right : symPos k hk z p + 1 = symPos k hk z (p + 1) := by
            rw [symPos_succ k hk hp, hzp]; simp [sigma, hlt]
          refine ⟨by omega, ?_, ?_⟩
          · rw [show symPos k hk z p - (sigmaList k hk w').length = symPos k hk z (p - w'.length) by omega]
            exact hlift_slice (p - w'.length) w' hleft
          · rw [hpos_right]
            exact hlift_slice (p + 1) w' hright
        · simp at hd heq

/-- **Wing-Mismatch Strong Induction:** For any `n`, `a ≥ n + 1`, `b ≥ n`, the strings
    `[0, 0] ++ M r n ++ [0, 0] ++ (M r b).map (tau r)` and `[0, 0] ++ M r a`
    disagree at some index `d < 2 * Lval r n` (in fact `d < Lval r n + Lval r (n - k) + ...`). -/
theorem wing_mismatch_exists {r : ℕ} (hr : 2 ≤ r) :
    ∀ n a b, n + 1 ≤ a → n ≤ b →
      ∃ d < 2 * Lval r n,
        ([0, 0] ++ M r n ++ [0, 0] ++ (M r b).map (tau r))[d]? ≠ ([0, 0] ++ M r a)[d]? := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b ha hb
    set k := 2 * r + 1
    by_cases h1 : n < 2 * r - 1
    · -- M r n = P r n, M r (n + 1) = P r (n + 1) has a nonzero letter in {1..r} at index |M r n|
      -- whereas [0, 0] ++ M r n ++ [0, 0] ++ ... has 0 at index 2 + |M r n|!
      refine ⟨Lval r n, by unfold Lval; omega, ?_⟩
      have hlen_n : ([0, 0] ++ M r n).length = Lval r n := by unfold Lval; simp
      have hl : ([0, 0] ++ M r n ++ [0, 0] ++ (M r b).map (tau r))[Lval r n]? = some 0 := by
        rw [List.append_assoc, List.getElem?_append_right (by omega), hlen_n, Nat.sub_self]; rfl
      rcases M_prefix_le hr ha with ⟨t, ht⟩
      have hlt : (M r n).length < (M r (n + 1)).length := by
        rw [M_lt_k (by omega), M_lt_k (by omega)]; exact Pext_length_lt_succ hr (by omega)
      have hmem : (M r (n + 1))[(M r n).length]'hlt ∈ P r (n + 1) := by
        have hmeq : M r (n + 1) = P r (n + 1) := by rw [M_lt_k (by omega), Pext_lt (by omega)]
        exact hmeq ▸ List.getElem_mem hlt
      have hne0 : (M r (n + 1))[(M r n).length]'hlt ≠ 0 := by
        have := P_mem_bounds hr (by omega) hmem; omega
      have hr' : ([0, 0] ++ M r a)[Lval r n]? = some ((M r (n + 1))[(M r n).length]'hlt) := by
        rw [← ht, List.getElem?_append_right (by simp [Lval]),
            show Lval r n - ([0, 0] : List ℕ).length = (M r n).length by unfold Lval; simp,
            List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt]
      rw [hl, hr']
      intro heq; exact hne0 (Option.some.inj heq).symm
    · by_cases h2 : n = 2 * r - 1
      · refine ⟨Lval r n + 1, by unfold Lval; have := M_length_pos hr n; omega, ?_⟩
        have hlen_n : ([0, 0] ++ M r n).length = Lval r n := by unfold Lval; simp
        have hl : ([0, 0] ++ M r n ++ [0, 0] ++ (M r b).map (tau r))[Lval r n + 1]? = some 0 := by
          rw [List.append_assoc, List.getElem?_append_right (by omega), hlen_n,
              show Lval r n + 1 - Lval r n = 1 by omega]; rfl
        rcases M_prefix_le hr ha with ⟨t, ht⟩
        have hM_n : M r n = R r := by
          rw [h2, M_lt_k (by omega), Pext_lt (by omega), P_last hr]
        have hM_n1 : M r (n + 1) = R r ++ [0] ++ R r := by
          rw [show n + 1 = 2 * r by omega, M_lt_k (by omega), Pext_top]; rfl
        have hr' : ([0, 0] ++ M r a)[Lval r n + 1]? = some 1 := by
          rw [← ht, List.getElem?_append_right (by simp [Lval]),
              show Lval r n + 1 - ([0, 0] : List ℕ).length = (R r).length + 1 by unfold Lval; rw [hM_n]; simp,
              List.getElem?_append_left (by rw [hM_n1]; simp; have := R_length_ge_sixteen hr; omega),
              hM_n1, List.getElem?_append_right (by simp)]
          have hsub : (R r).length + 1 - (R r ++ [0]).length = 0 := by simp
          rw [hsub, List.getElem?_eq_getElem (by have := R_length_ge_sixteen hr; omega), R_getElem_zero hr]
        rw [hl, hr']; simp
      · by_cases h3 : n = 2 * r
        · refine ⟨Lval r n + 2, by unfold Lval; have := M_length_pos hr n; omega, ?_⟩
          have hlen_n : ([0, 0] ++ M r n ++ [0, 0]).length = Lval r n + 2 := by
            unfold Lval; simp
          have hl : ([0, 0] ++ M r n ++ [0, 0] ++ (M r b).map (tau r))[Lval r n + 2]? = some (r + 1) := by
            rw [List.getElem?_append_right (by omega), hlen_n, Nat.sub_self,
                List.getElem?_map, List.getElem?_eq_getElem (M_length_pos hr b), M_getElem_zero hr b]
            simp [tau]; split_ifs <;> omega
          rcases M_prefix_le hr ha with ⟨t, ht⟩
          have hM_n : M r n = Ptop r := by
            rw [h3, M_lt_k (by omega), Pext_top]
          have hM_n1 : M r (n + 1) = Ptop r ++ [0, 0] ++ Ptop r := by
            rw [show n + 1 = 2 * r + 1 by omega, M_eq_k]; rfl
          have hr' : ([0, 0] ++ M r a)[Lval r n + 2]? = some 1 := by
            rw [← ht, List.getElem?_append_right (by simp [Lval]),
                show Lval r n + 2 - ([0, 0] : List ℕ).length = (Ptop r).length + 2 by unfold Lval; rw [hM_n]; simp,
                List.getElem?_append_left (by rw [hM_n1]; simp; have := Pext_length_pos (j := 2 * r) hr; rw [Pext_top] at this; omega),
                hM_n1, List.getElem?_append_right (by simp)]
            have hsub : (Ptop r).length + 2 - (Ptop r ++ [0, 0]).length = 0 := by simp
            rw [hsub]
            have h0 : (Ptop r)[0]? = some 1 := by
              rw [← Pext_top, List.getElem?_eq_getElem (Pext_length_pos hr), Pext_getElem_zero hr]
            exact h0
          rw [hl, hr']
          intro heq; have := Option.some.inj heq; omega
        · have hnk : 2 * r + 1 ≤ n := by omega
          rcases M_prefix_le hr ha with ⟨t, ht⟩
          have hM_n1 := M_succ_ge_k (r := r) (n := n) hnk
          have hih := ih (n - (2 * r + 1)) (by omega) b n (by omega) (by omega)
          rcases hih with ⟨d', hd', hne'⟩
          have hL_ge : 2 * Lval r (n - (2 * r + 1)) ≤ Lval r n := by
            have := Lval_shift_k_ge_16 hr (n - (2 * r + 1))
            rw [show n - (2 * r + 1) + (2 * r + 1) = n by omega] at this
            omega
          refine ⟨Lval r n + d', by omega, ?_⟩
          have hlen_n : ([0, 0] ++ M r n).length = Lval r n := by unfold Lval; simp
          have hl : ([0, 0] ++ M r n ++ [0, 0] ++ (M r b).map (tau r))[Lval r n + d']? =
              (([0, 0] ++ M r b)[d']?).map (tau r) := by
            rw [List.append_assoc, List.getElem?_append_right (by omega), hlen_n,
                Nat.add_sub_cancel_left]
            have hmap : [0, 0] ++ (M r b).map (tau r) = ([0, 0] ++ M r b).map (tau r) := by
              simp [tau_zero]
            rw [hmap, List.getElem?_map]
          have hr_eq : ([0, 0] ++ M r a)[Lval r n + d']? =
              (([0, 0] ++ M r (n - (2 * r + 1)) ++ [0, 0] ++ (M r n).map (tau r))[d']?).map (tau r) := by
            have hprefix : ([0, 0] ++ M r n) ++ ([0, 0] ++ (M r (n - (2 * r + 1))).map (tau r) ++ [0, 0] ++ M r n) ++ t =
                [0, 0] ++ M r a := by
              rw [← ht, hM_n1]; simp [List.append_assoc]
            have hlen_tail : d' < ([0, 0] ++ (M r (n - (2 * r + 1))).map (tau r) ++ [0, 0] ++ M r n).length := by
              have hle' : 2 * Lval r (n - (2 * r + 1)) ≤ (M r n).length := by
                have := Lval_shift_k_ge_16 hr (n - (2 * r + 1))
                rw [show n - (2 * r + 1) + (2 * r + 1) = n by omega] at this
                have hpos := M_length_pos hr (n - (2 * r + 1))
                unfold Lval at this ⊢; omega
              simp only [List.length_append, List.length_cons, List.length_nil, List.length_map]
              omega
            rw [← hprefix, List.append_assoc, List.getElem?_append_right (by omega), hlen_n,
                Nat.add_sub_cancel_left, List.getElem?_append_left hlen_tail]
            have hmap : [0, 0] ++ (M r (n - (2 * r + 1))).map (tau r) ++ [0, 0] ++ M r n =
                ([0, 0] ++ M r (n - (2 * r + 1)) ++ [0, 0] ++ (M r n).map (tau r)).map (tau r) := by
              simp [tau_zero, List.map_map, Function.comp_def, tau_invol, List.append_assoc]
            rw [hmap, List.getElem?_map]
          rw [hl, hr_eq]
          intro heq
          apply hne'
          have hinj : Function.Injective (Option.map (tau r)) := Option.map_injective (tau_injective r)
          exact (hinj heq).symm

end RichWordsOddDisproof
