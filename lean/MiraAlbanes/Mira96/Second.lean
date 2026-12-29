import MiraAlbanes.Mira96.Graph
import MiraAlbanes.Mira96.Pend2

/-!
# The second resonance at `√5`

At `β = √5` every labelling has nullity at least four, since the six centres resonate. For a weighting
with the average, the kernel on the base is determined by few coordinates unless both marks carry resonant
centres and at least five centres resonate. With exactly five, some kernel vector is nonzero at `2`.
-/

open Matrix Finset Module

namespace LabelAverage.Mira96

/-- `√5`. -/
noncomputable def β : ℝ := √5

theorem β_pos : 0 < β := by unfold β; positivity

theorem β_sq : β ^ 2 = 5 := by unfold β; exact Real.sq_sqrt (by norm_num)

theorem yy_β : yy β = 4 / β := by
  have hb := β_pos.ne'
  rw [yy, eq_div_iff hb, sub_mul, div_mul_cancel₀ _ hb]
  nlinarith [β_sq]

theorem yy_β_pos : 0 < yy β := by rw [yy_β]; exact div_pos (by norm_num) β_pos

variable {W : Matrix Vtx Vtx ℝ}

theorem D2_β (h1 : Rig W) (u : Base) :
    D2 β W u = ((β * (4 - bsum (old W) u) / 4 : ℝ) : ℂ) := by
  rw [D2_eq h1, yy_β, div_div_eq_mul_div]
  congr 1
  ring

theorem D2_β_eq_zero (h1 : Rig W) (u : Base) : D2 β W u = 0 ↔ bsum (old W) u = 4 := by
  rw [D2_β h1, Complex.ofReal_eq_zero]
  have := β_pos
  constructor
  · intro h; field_simp at h; nlinarith
  · intro h; rw [h]; ring

theorem sum_empty_marks {v : Fin 6} (hv : marks v = 0) (g : Fin (marks v) → ℂ) : ∑ i, g i = 0 := by
  have : IsEmpty (Fin (marks v)) := by rw [hv]; infer_instance
  simp

theorem centre_cases (c : Σ v : Fin 6, Fin (marks v)) : c.1 = 0 ∨ c.1 = 1 := by
  rcases c with ⟨v, i⟩
  fin_cases v
  · left; rfl
  · right; rfl
  all_goals exact absurd i.2 (by simp [marks])

section Kernel

variable {Y : Matrix Base Base ℝ} (hY : Weighting (cor (SimpleGraph.cycleGraph 6) marks) Y)
  {d : Base → ℂ} {f : Base → ℂ}
include hY

theorem cyc_zero (u v : Fin 6) (h : ¬ (SimpleGraph.cycleGraph 6).Adj u v) :
    Y (Sum.inl u) (Sum.inl v) = 0 := by
  by_contra h0; exact h ((hY.supp _ _).mp h0)

theorem cyc_ne (u v : Fin 6) (h : (SimpleGraph.cycleGraph 6).Adj u v) :
    (Y (Sum.inl u) (Sum.inl v) : ℂ) ≠ 0 := by
  exact_mod_cast (hY.supp (Sum.inl u) (Sum.inl v)).mpr h

theorem cen_ne (j : Fin 6) (i : Fin (marks j)) : (Y (Sum.inl j) (Sum.inr ⟨j, i⟩) : ℂ) ≠ 0 := by
  exact_mod_cast (hY.supp (Sum.inl j) (Sum.inr ⟨j, i⟩)).mpr rfl

theorem row (hf : f ∈ nker d Y) (v : Fin 6) :
    d (Sum.inl v) * f (Sum.inl v) +
      Complex.I * ∑ w, (Y (Sum.inl v) (Sum.inl w) : ℂ) * f (Sum.inl w) +
      Complex.I * ∑ i, (Y (Sum.inl v) (Sum.inr ⟨v, i⟩) : ℂ) * f (Sum.inr ⟨v, i⟩) = 0 := by
  have := congrFun (mem_nker.mp hf) (Sum.inl v)
  rwa [hY.isPend.mulVec_inl] at this

theorem cen_eq (hf : f ∈ nker d Y) (c : Σ v : Fin 6, Fin (marks v)) :
    d (Sum.inr c) * f (Sum.inr c) = Complex.I * (Y (Sum.inl c.1) (Sum.inr c) * f (Sum.inl c.1)) :=
  hY.isPend.nker_inr hf c

/-- A resonant centre kills its mark. -/
theorem mark_zero (hf : f ∈ nker d Y) {j : Fin 6} {i : Fin (marks j)} (hr : d (Sum.inr ⟨j, i⟩) = 0) :
    f (Sum.inl j) = 0 := by
  have h := cen_eq hY hf ⟨j, i⟩
  rw [hr, zero_mul] at h
  have h2 := (mul_eq_zero.mp h.symm).resolve_left Complex.I_ne_zero
  exact (mul_eq_zero.mp h2).resolve_left (cen_ne hY j i)

/-- A nonresonant centre at a vanishing mark vanishes. -/
theorem cen_zero (hf : f ∈ nker d Y) {c : Σ v : Fin 6, Fin (marks v)} (hr : d (Sum.inr c) ≠ 0)
    (hm : f (Sum.inl c.1) = 0) : f (Sum.inr c) = 0 := by
  have h := cen_eq hY hf c
  rw [hm, mul_zero, mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left hr

theorem row_free (hf : f ∈ nker d Y) {v : Fin 6} (hv : marks v = 0) :
    d (Sum.inl v) * f (Sum.inl v) +
      Complex.I * ∑ w, (Y (Sum.inl v) (Sum.inl w) : ℂ) * f (Sum.inl w) = 0 := by
  have := row hY hf v
  rwa [sum_empty_marks hv, mul_zero, add_zero] at this

/-- Propagation along the free path `2, 3, 4, 5`: two consecutive zeros give the next one. -/
theorem prop_fwd (hf : f ∈ nker d Y) (h1 : f (Sum.inl 1) = 0) (h2 : f (Sum.inl 2) = 0) :
    f (Sum.inl 3) = 0 ∧ f (Sum.inl 4) = 0 ∧ f (Sum.inl 5) = 0 := by
  have r2 := row_free hY hf (v := 2) rfl
  have r3 := row_free hY hf (v := 3) rfl
  have r4 := row_free hY hf (v := 4) rfl
  simp only [Fin.sum_univ_six, cyc_zero hY 2 0 (by decide), cyc_zero hY 2 2 (by decide),
    cyc_zero hY 2 4 (by decide), cyc_zero hY 2 5 (by decide), cyc_zero hY 3 0 (by decide),
    cyc_zero hY 3 1 (by decide), cyc_zero hY 3 3 (by decide), cyc_zero hY 3 5 (by decide),
    cyc_zero hY 4 0 (by decide), cyc_zero hY 4 1 (by decide), cyc_zero hY 4 2 (by decide),
    cyc_zero hY 4 4 (by decide), Complex.ofReal_zero, zero_mul, zero_add, add_zero] at r2 r3 r4
  have f3 : f (Sum.inl 3) = 0 := by
    rw [h1, h2] at r2
    simpa [Complex.I_ne_zero, cyc_ne hY 2 3 (by decide)] using r2
  have f4 : f (Sum.inl 4) = 0 := by
    rw [h2, f3] at r3
    simpa [Complex.I_ne_zero, cyc_ne hY 3 4 (by decide)] using r3
  have f5 : f (Sum.inl 5) = 0 := by
    rw [f3, f4] at r4
    simpa [Complex.I_ne_zero, cyc_ne hY 4 5 (by decide)] using r4
  exact ⟨f3, f4, f5⟩

theorem prop_bwd (hf : f ∈ nker d Y) (h0 : f (Sum.inl 0) = 0) (h5 : f (Sum.inl 5) = 0) :
    f (Sum.inl 4) = 0 ∧ f (Sum.inl 3) = 0 ∧ f (Sum.inl 2) = 0 := by
  have r5 := row_free hY hf (v := 5) rfl
  have r4 := row_free hY hf (v := 4) rfl
  have r3 := row_free hY hf (v := 3) rfl
  simp only [Fin.sum_univ_six, cyc_zero hY 5 1 (by decide), cyc_zero hY 5 2 (by decide),
    cyc_zero hY 5 3 (by decide), cyc_zero hY 5 5 (by decide), cyc_zero hY 3 0 (by decide),
    cyc_zero hY 3 1 (by decide), cyc_zero hY 3 3 (by decide), cyc_zero hY 3 5 (by decide),
    cyc_zero hY 4 0 (by decide), cyc_zero hY 4 1 (by decide), cyc_zero hY 4 2 (by decide),
    cyc_zero hY 4 4 (by decide), Complex.ofReal_zero, zero_mul, zero_add, add_zero] at r5 r4 r3
  have f4 : f (Sum.inl 4) = 0 := by
    rw [h0, h5] at r5
    simpa [Complex.I_ne_zero, cyc_ne hY 5 4 (by decide)] using r5
  have f3 : f (Sum.inl 3) = 0 := by
    rw [f4, h5] at r4
    simpa [Complex.I_ne_zero, cyc_ne hY 4 3 (by decide)] using r4
  have f2 : f (Sum.inl 2) = 0 := by
    rw [f3, f4] at r3
    simpa [Complex.I_ne_zero, cyc_ne hY 3 2 (by decide)] using r3
  exact ⟨f4, f3, f2⟩

/-- At a mark whose other entries vanish, the centre sum reduces to one centre. -/
theorem mark_cen (hf : f ∈ nker d Y) (j : Fin 6) (a b : Fin 6) (hab : ∀ w, w ≠ a → w ≠ b →
      Y (Sum.inl j) (Sum.inl w) = 0)
    (hj : f (Sum.inl j) = 0) (ha : f (Sum.inl a) = 0) (hb : f (Sum.inl b) = 0) (i0 : Fin (marks j))
    (hc : ∀ i, i ≠ i0 → f (Sum.inr ⟨j, i⟩) = 0) : f (Sum.inr ⟨j, i0⟩) = 0 := by
  have r := row hY hf j
  have s1 : ∑ w, (Y (Sum.inl j) (Sum.inl w) : ℂ) * f (Sum.inl w) = 0 := by
    refine Finset.sum_eq_zero fun w _ => ?_
    by_cases hwa : w = a
    · rw [hwa, ha, mul_zero]
    by_cases hwb : w = b
    · rw [hwb, hb, mul_zero]
    rw [hab w hwa hwb]; simp
  have s2 : ∑ i, (Y (Sum.inl j) (Sum.inr ⟨j, i⟩) : ℂ) * f (Sum.inr ⟨j, i⟩) =
      (Y (Sum.inl j) (Sum.inr ⟨j, i0⟩) : ℂ) * f (Sum.inr ⟨j, i0⟩) :=
    Finset.sum_eq_single i0 (fun i _ hi => by rw [hc i hi, mul_zero]) (by simp)
  rw [hj, mul_zero, s1, mul_zero, zero_add, s2, zero_add] at r
  have h2 := (mul_eq_zero.mp r).resolve_left Complex.I_ne_zero
  exact (mul_eq_zero.mp h2).resolve_left (cen_ne hY j i0)

end Kernel

theorem sigma_ne_of_fst {a b : Fin 6} (h : a ≠ b) (i : Fin (marks a)) (k : Fin (marks b)) :
    (⟨a, i⟩ : Σ v : Fin 6, Fin (marks v)) ≠ ⟨b, k⟩ := fun e => h (congrArg Sigma.fst e)

theorem sigma_ne_of_snd {a : Fin 6} {i k : Fin (marks a)} (h : i ≠ k) :
    (⟨a, i⟩ : Σ v : Fin 6, Fin (marks v)) ≠ ⟨a, k⟩ := fun e => h (eq_of_heq (Sigma.mk.inj_iff.mp e).2)

end LabelAverage.Mira96
