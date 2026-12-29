import MiraAlbanes.Mira96.Second

/-!
# The second resonance: counting resonant centres
-/

open Matrix Finset Module

namespace LabelAverage.Mira96

variable {W : Matrix Vtx Vtx ℝ}

/-- The resonant centres. -/
noncomputable def Rs (W : Matrix Vtx Vtx ℝ) : Finset (Σ v : Fin 6, Fin (marks v)) :=
  univ.filter fun c => bsum (old W) (Sum.inr c) = 4

theorem card_mark0 : (univ.filter fun c : Σ v : Fin 6, Fin (marks v) => c.1 = 0).card = 3 := by
  decide

theorem card_mark1 : (univ.filter fun c : Σ v : Fin 6, Fin (marks v) => c.1 = 1).card = 3 := by
  decide

section Kernel

variable {Y : Matrix Base Base ℝ} (hY : Weighting (cor (SimpleGraph.cycleGraph 6) marks) Y)
  {d : Base → ℂ} {f : Base → ℂ}
include hY

/-- At a mark with vanishing coordinate, vanishing centres and one vanishing neighbour, the other
neighbour vanishes. -/
theorem mark_nbr (hf : f ∈ nker d Y) (j a w : Fin 6)
    (hab : ∀ u, u ≠ a → u ≠ w → Y (Sum.inl j) (Sum.inl u) = 0)
    (hadj : (SimpleGraph.cycleGraph 6).Adj j w) (hj : f (Sum.inl j) = 0) (ha : f (Sum.inl a) = 0)
    (hc : ∀ i, f (Sum.inr ⟨j, i⟩) = 0) : f (Sum.inl w) = 0 := by
  have r := row hY hf j
  have s1 : ∑ u, (Y (Sum.inl j) (Sum.inl u) : ℂ) * f (Sum.inl u) =
      (Y (Sum.inl j) (Sum.inl w) : ℂ) * f (Sum.inl w) := by
    refine Finset.sum_eq_single w (fun u _ hu => ?_) (by simp)
    by_cases hua : u = a
    · rw [hua, ha, mul_zero]
    rw [hab u hua hu]; simp
  have s2 : ∑ i, (Y (Sum.inl j) (Sum.inr ⟨j, i⟩) : ℂ) * f (Sum.inr ⟨j, i⟩) = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [hc i, mul_zero]
  rw [hj, mul_zero, zero_add, s1, s2, mul_zero, add_zero] at r
  have h2 := (mul_eq_zero.mp r).resolve_left Complex.I_ne_zero
  exact (mul_eq_zero.mp h2).resolve_left (cyc_ne hY j w hadj)

end Kernel

theorem nonadj (j u : Fin 6) (a w : Fin 6) (hj : ∀ u, (SimpleGraph.cycleGraph 6).Adj j u → u = a ∨ u = w)
    (hua : u ≠ a) (huw : u ≠ w) : ¬ (SimpleGraph.cycleGraph 6).Adj j u := fun h =>
  (hj u h).elim hua huw

theorem nb0 : ∀ u, (SimpleGraph.cycleGraph 6).Adj 0 u → u = 1 ∨ u = 5 := by decide
theorem nb1 : ∀ u, (SimpleGraph.cycleGraph 6).Adj 1 u → u = 0 ∨ u = 2 := by decide

/-- If no centre at mark `0` resonates, the kernel has dimension at most three. -/
theorem none0 (h : Weighting G96 W) (h1 : Rig W)
    (hn : ∀ i : Fin (marks 0), bsum (old W) (Sum.inr ⟨0, i⟩) ≠ 4) :
    finrank ℂ (nker (D2 β W) (old (old W))) ≤ 3 := by
  have hY := h.old.old
  by_cases ex1 : ∃ i1 : Fin (marks 1), bsum (old W) (Sum.inr ⟨1, i1⟩) = 4
  · obtain ⟨i1, r1⟩ := ex1
    let J : Finset Base := insert (Sum.inl 0)
      (((univ.filter fun c : Σ v : Fin 6, Fin (marks v) => c.1 = 1).erase ⟨1, i1⟩).image (Sum.inr : _ → Base))
    have hJ : J.card ≤ 3 := by
      refine (card_insert_le _ _).trans ?_
      have := (card_image_le (s := ((univ.filter fun c : Σ v : Fin 6, Fin (marks v) => c.1 = 1).erase
        ⟨1, i1⟩)) (f := (Sum.inr : _ → Base)))
      rw [card_erase_of_mem (by simp), card_mark1] at this
      omega
    refine (finrank_le_card_of_coords _ J fun f hf hz => ?_).trans hJ
    have f0 : f (Sum.inl 0) = 0 := hz _ (mem_insert_self _ _)
    have f1 := mark_zero hY hf ((D2_β_eq_zero h1 _).mpr r1)
    have c0 : ∀ i, f (Sum.inr ⟨0, i⟩) = 0 := fun i =>
      cen_zero hY hf (fun e => hn i ((D2_β_eq_zero h1 _).mp e)) f0
    have c1 : ∀ i, i ≠ i1 → f (Sum.inr ⟨1, i⟩) = 0 := fun i hi =>
      hz _ (mem_insert_of_mem (mem_image_of_mem _ (mem_erase.mpr ⟨sigma_ne_of_snd hi, by simp⟩)))
    have f5 := mark_nbr hY hf 0 1 5 (fun u hu1 hu5 => cyc_zero hY 0 u (nonadj 0 u 1 5 nb0 hu1 hu5))
      (by decide) f0 f1 c0
    obtain ⟨f4, f3, f2⟩ := prop_bwd hY hf f0 f5
    have fc1 := mark_cen hY hf 1 0 2 (fun u hu0 hu2 => cyc_zero hY 1 u (nonadj 1 u 0 2 nb1 hu0 hu2))
      f1 f0 f2 i1 c1
    funext u
    rcases u with v | c
    · fin_cases v <;> assumption
    · rcases c with ⟨v, i⟩
      fin_cases v
      · exact c0 i
      · by_cases hi : i = i1
        · subst hi; exact fc1
        · exact c1 i hi
      all_goals exact absurd i.2 (by simp [marks])
  · push Not at ex1
    let J : Finset Base := {Sum.inl 0, Sum.inl 1}
    have hJ : J.card ≤ 3 := (card_insert_le _ _).trans (by simp)
    refine (finrank_le_card_of_coords _ J fun f hf hz => ?_).trans hJ
    have f0 : f (Sum.inl 0) = 0 := hz _ (by simp [J])
    have f1 : f (Sum.inl 1) = 0 := hz _ (by simp [J])
    have c0 : ∀ i, f (Sum.inr ⟨0, i⟩) = 0 := fun i =>
      cen_zero hY hf (fun e => hn i ((D2_β_eq_zero h1 _).mp e)) f0
    have c1 : ∀ i, f (Sum.inr ⟨1, i⟩) = 0 := fun i =>
      cen_zero hY hf (fun e => ex1 i ((D2_β_eq_zero h1 _).mp e)) f1
    have f2 := mark_nbr hY hf 1 0 2 (fun u hu0 hu2 => cyc_zero hY 1 u (nonadj 1 u 0 2 nb1 hu0 hu2))
      (by decide) f1 f0 c1
    obtain ⟨f3, f4, f5⟩ := prop_fwd hY hf f1 f2
    funext u
    rcases u with v | c
    · fin_cases v <;> assumption
    · rcases c with ⟨v, i⟩
      fin_cases v
      · exact c0 i
      · exact c1 i
      all_goals exact absurd i.2 (by simp [marks])

/-- If a centre at mark `0` resonates but none at mark `1`, the kernel has dimension at most three. -/
theorem none1 (h : Weighting G96 W) (h1 : Rig W) {i0 : Fin (marks 0)}
    (r0 : bsum (old W) (Sum.inr ⟨0, i0⟩) = 4)
    (hn : ∀ i : Fin (marks 1), bsum (old W) (Sum.inr ⟨1, i⟩) ≠ 4) :
    finrank ℂ (nker (D2 β W) (old (old W))) ≤ 3 := by
  have hY := h.old.old
  let J : Finset Base := insert (Sum.inl 1)
    (((univ.filter fun c : Σ v : Fin 6, Fin (marks v) => c.1 = 0).erase ⟨0, i0⟩).image (Sum.inr : _ → Base))
  have hJ : J.card ≤ 3 := by
    refine (card_insert_le _ _).trans ?_
    have := (card_image_le (s := ((univ.filter fun c : Σ v : Fin 6, Fin (marks v) => c.1 = 0).erase
      ⟨0, i0⟩)) (f := (Sum.inr : _ → Base)))
    rw [card_erase_of_mem (by simp), card_mark0] at this
    omega
  refine (finrank_le_card_of_coords _ J fun f hf hz => ?_).trans hJ
  have f1 : f (Sum.inl 1) = 0 := hz _ (mem_insert_self _ _)
  have f0 := mark_zero hY hf ((D2_β_eq_zero h1 _).mpr r0)
  have c1 : ∀ i, f (Sum.inr ⟨1, i⟩) = 0 := fun i =>
    cen_zero hY hf (fun e => hn i ((D2_β_eq_zero h1 _).mp e)) f1
  have c0 : ∀ i, i ≠ i0 → f (Sum.inr ⟨0, i⟩) = 0 := fun i hi =>
    hz _ (mem_insert_of_mem (mem_image_of_mem _ (mem_erase.mpr ⟨sigma_ne_of_snd hi, by simp⟩)))
  have f2 := mark_nbr hY hf 1 0 2 (fun u hu0 hu2 => cyc_zero hY 1 u (nonadj 1 u 0 2 nb1 hu0 hu2))
    (by decide) f1 f0 c1
  obtain ⟨f3, f4, f5⟩ := prop_fwd hY hf f1 f2
  have fc0 := mark_cen hY hf 0 1 5 (fun u hu1 hu5 => cyc_zero hY 0 u (nonadj 0 u 1 5 nb0 hu1 hu5))
    f0 f1 f5 i0 c0
  funext u
  rcases u with v | c
  · fin_cases v <;> assumption
  · rcases c with ⟨v, i⟩
    fin_cases v
    · by_cases hi : i = i0
      · subst hi; exact fc0
      · exact c0 i hi
    · exact c1 i
    all_goals exact absurd i.2 (by simp [marks])

/-- Both marks resonate: the kernel is determined by the coordinate at `2` and all but two resonant
centres. -/
theorem det_both (h : Weighting G96 W) (h1 : Rig W) {i0 : Fin (marks 0)} {i1 : Fin (marks 1)}
    (r0 : bsum (old W) (Sum.inr ⟨0, i0⟩) = 4) (r1 : bsum (old W) (Sum.inr ⟨1, i1⟩) = 4)
    {f : Base → ℂ} (hf : f ∈ nker (D2 β W) (old (old W))) (f2 : f (Sum.inl 2) = 0)
    (hc : ∀ c ∈ Rs W, c ≠ ⟨0, i0⟩ → c ≠ ⟨1, i1⟩ → f (Sum.inr c) = 0) : f = 0 := by
  have hY := h.old.old
  have f0 := mark_zero hY hf ((D2_β_eq_zero h1 _).mpr r0)
  have f1 := mark_zero hY hf ((D2_β_eq_zero h1 _).mpr r1)
  have hm : ∀ c : Σ v : Fin 6, Fin (marks v), f (Sum.inl c.1) = 0 := fun c => by
    rcases centre_cases c with e | e <;> rw [e] <;> assumption
  have hcen : ∀ c, c ≠ ⟨0, i0⟩ → c ≠ ⟨1, i1⟩ → f (Sum.inr c) = 0 := by
    intro c hc0 hc1
    by_cases hr : bsum (old W) (Sum.inr c) = 4
    · exact hc c (by simp [Rs, hr]) hc0 hc1
    · exact cen_zero hY hf (fun e => hr ((D2_β_eq_zero h1 _).mp e)) (hm c)
  obtain ⟨f3, f4, f5⟩ := prop_fwd hY hf f1 f2
  have fc0 := mark_cen hY hf 0 1 5 (fun u hu1 hu5 => cyc_zero hY 0 u (nonadj 0 u 1 5 nb0 hu1 hu5))
    f0 f1 f5 i0 (fun i hi => hcen _ (sigma_ne_of_snd hi) (sigma_ne_of_fst (by decide) _ _))
  have fc1 := mark_cen hY hf 1 0 2 (fun u hu0 hu2 => cyc_zero hY 1 u (nonadj 1 u 0 2 nb1 hu0 hu2))
    f1 f0 f2 i1 (fun i hi => hcen _ (sigma_ne_of_fst (by decide) _ _) (sigma_ne_of_snd hi))
  funext u
  rcases u with v | c
  · fin_cases v <;> assumption
  · by_cases e0 : c = ⟨0, i0⟩
    · rw [e0]; exact fc0
    by_cases e1 : c = ⟨1, i1⟩
    · rw [e1]; exact fc1
    exact hcen c e0 e1

variable [DecidableRel G96.Adj]

/-- Every labelling has nullity at least four at `√5`, hence so has the weighting. -/
theorem null_four (h : Weighting G96 W)
    (hav : ∀ x : ℂ, (nmat (fun _ => x) W).det = avgDet G96 x) (h1 : Rig W) :
    4 ≤ finrank ℂ (nker (D2 β W) (old (old W))) := by
  have hu : ∀ l : Vtx ≃ Fin (Fintype.card Vtx), UnitWeighting G96 (skewR G96 l) :=
    fun l => unitWeighting_skewR _ l.injective
  have hβ : β ≠ 0 := β_pos.ne'
  have hy : yy β ≠ 0 := yy_β_pos.ne'
  have hS : ({0, 1} : Finset (Fin 6)).card = 2 := by decide
  have h4 := transfer G96 h.skew hav β (Fintype.card (Σ v : Fin 6, Fin (marks v)) - 2) fun l => by
    rw [fr_D2 (hu l).toWeighting (hu l).rig hβ hy]
    have := (hu l).old.old.toWeighting.isPend.card_le_supp (D2 β (skewR G96 l))
      (fun c => by rw [D2_β_eq_zero (hu l).rig, (hu l).bsum_old]; simp [arms])
      {0, 1} (by intro a ha; fin_cases a <;> simp_all [marks])
    rw [hS] at this
    exact Nat.sub_le_iff_le_add.mpr this
  rw [fr_D2 h h1 hβ hy, card_centres] at h4
  exact h4

/-- **Second resonance.** At least five centres resonate, and with exactly five some kernel vector
on the base is nonzero at `2`. -/
theorem second (h : Weighting G96 W)
    (hav : ∀ x : ℂ, (nmat (fun _ => x) W).det = avgDet G96 x) (h1 : Rig W) :
    5 ≤ (Rs W).card ∧
      ((Rs W).card = 5 → ∃ f ∈ nker (D2 β W) (old (old W)), f (Sum.inl 2) ≠ 0) := by
  have hdim := null_four h hav h1
  have ex0 : ∃ i0 : Fin (marks 0), bsum (old W) (Sum.inr ⟨0, i0⟩) = 4 := by
    by_contra hn
    push Not at hn
    have := none0 h h1 hn
    omega
  obtain ⟨i0, r0⟩ := ex0
  have ex1 : ∃ i1 : Fin (marks 1), bsum (old W) (Sum.inr ⟨1, i1⟩) = 4 := by
    by_contra hn
    push Not at hn
    have := none1 h h1 r0 hn
    omega
  obtain ⟨i1, r1⟩ := ex1
  have m0 : (⟨0, i0⟩ : Σ v : Fin 6, Fin (marks v)) ∈ Rs W := by simp [Rs, r0]
  have m1 : (⟨1, i1⟩ : Σ v : Fin 6, Fin (marks v)) ∈ (Rs W).erase ⟨0, i0⟩ :=
    mem_erase.mpr ⟨sigma_ne_of_fst (by decide) _ _, by simp [Rs, r1]⟩
  have hcard : (((Rs W).erase ⟨0, i0⟩).erase ⟨1, i1⟩).card = (Rs W).card - 2 := by
    rw [card_erase_of_mem m1, card_erase_of_mem m0]; omega
  have memJ : ∀ c ∈ Rs W, c ≠ ⟨0, i0⟩ → c ≠ ⟨1, i1⟩ →
      (Sum.inr c : Base) ∈ (((Rs W).erase ⟨0, i0⟩).erase ⟨1, i1⟩).image (Sum.inr : _ → Base) :=
    fun c hc h0 h1' => mem_image_of_mem _ (mem_erase.mpr ⟨h1', mem_erase.mpr ⟨h0, hc⟩⟩)
  have hle : finrank ℂ (nker (D2 β W) (old (old W))) ≤ (Rs W).card - 2 + 1 := by
    refine (finrank_le_card_of_coords _
      (insert (Sum.inl 2) ((((Rs W).erase ⟨0, i0⟩).erase ⟨1, i1⟩).image (Sum.inr : _ → Base)))
      fun f hf hz => det_both h h1 r0 r1 hf (hz _ (mem_insert_self _ _))
        fun c hc h0 h1' => hz _ (mem_insert_of_mem (memJ c hc h0 h1'))).trans ?_
    refine (card_insert_le _ _).trans ?_
    have := card_image_le (s := ((Rs W).erase ⟨0, i0⟩).erase ⟨1, i1⟩) (f := (Sum.inr : _ → Base))
    omega
  refine ⟨by omega, fun h5 => ?_⟩
  by_contra hno
  push Not at hno
  have hle2 : finrank ℂ (nker (D2 β W) (old (old W))) ≤ (Rs W).card - 2 := by
    refine (finrank_le_card_of_coords _ ((((Rs W).erase ⟨0, i0⟩).erase ⟨1, i1⟩).image (Sum.inr : _ → Base))
      fun f hf hz => det_both h h1 r0 r1 hf (hno f hf)
        fun c hc h0 h1' => hz _ (memJ c hc h0 h1')).trans ?_
    have := card_image_le (s := ((Rs W).erase ⟨0, i0⟩).erase ⟨1, i1⟩) (f := (Sum.inr : _ → Base))
    omega
  omega

end LabelAverage.Mira96
