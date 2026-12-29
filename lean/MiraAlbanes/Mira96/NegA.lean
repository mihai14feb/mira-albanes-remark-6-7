import MiraAlbanes.Mira96.Core96
import MiraAlbanes.Mira96.Second2
import MiraAlbanes.Mira96.Moments

/-!
# Four eigenvalues of `i X` below `-√5`

The labelling average has four simple sign changes in `(9/4, 4)`. For a weighting with the average they
give four eigenvectors of `√5 + i X` with negative eigenvalues.
-/

open Matrix Finset Module

namespace LabelAverage.Mira96

/-- The labelling average on the cycle, without the constant term. -/
noncomputable def Fv (x : ℝ) : ℝ := Phi (fun v => Vf x - (marks v : ℝ) / Yc x) (fun _ => 1) 0

theorem Fv_a : 434 < Fv (9 / 4) := by norm_num [Fv, Phi, S1, S2, Vf, Yc, yy, marks]
theorem Fv_b : Fv (5 / 2) < -21 := by norm_num [Fv, Phi, S1, S2, Vf, Yc, yy, marks]
theorem Fv_c : 4 < Fv (14 / 5) := by norm_num [Fv, Phi, S1, S2, Vf, Yc, yy, marks]
theorem Fv_d : Fv (13 / 4) < -8 := by norm_num [Fv, Phi, S1, S2, Vf, Yc, yy, marks]
theorem Fv_e : 177 < Fv 4 := by norm_num [Fv, Phi, S1, S2, Vf, Yc, yy, marks]

theorem Yc_pos {x : ℝ} (hx : 9 / 4 ≤ x) : 0 < Yc x := by
  have hx0 : x ≠ 0 := by linarith
  rw [Yc, yy_eq hx0, div_div_eq_mul_div, sub_pos, div_lt_iff₀ (by nlinarith)]
  nlinarith

theorem facts_I {x : ℝ} (hx : 9 / 4 ≤ x) : x ≠ 0 ∧ yy x ≠ 0 ∧ Yc x ≠ 0 :=
  ⟨by linarith, (yy_pos (by linarith)).ne', (Yc_pos hx).ne'⟩

theorem Fv_cont : ContinuousOn Fv (Set.Icc (9 / 4) 4) := by
  intro x hx
  have h0 : x ≠ 0 := (facts_I hx.1).1
  have h1 : x - 1 / x ≠ 0 := (facts_I hx.1).2.1
  have h2 : x - 4 / (x - 1 / x) ≠ 0 := (facts_I hx.1).2.2
  apply ContinuousAt.continuousWithinAt
  unfold Fv Phi S1 S2 Vf Yc yy
  fun_prop (disch := assumption)

/-- Four distinct points in `(9/4, 4)` where `Fv = K`. -/
theorem four_roots {K : ℝ} (hK0 : 0 ≤ K) (hK4 : K ≤ 4) :
    ∃ r : Fin 4 → ℝ, Function.Injective r ∧ (∀ j, 9 / 4 < r j ∧ r j < 4) ∧ ∀ j, Fv (r j) = K := by
  have c1 := Fv_cont.mono (Set.Icc_subset_Icc le_rfl (by norm_num : (5 / 2 : ℝ) ≤ 4))
  have c2 := Fv_cont.mono (Set.Icc_subset_Icc (by norm_num : (9 / 4 : ℝ) ≤ 5 / 2)
    (by norm_num : (14 / 5 : ℝ) ≤ 4))
  have c3 := Fv_cont.mono (Set.Icc_subset_Icc (by norm_num : (9 / 4 : ℝ) ≤ 14 / 5)
    (by norm_num : (13 / 4 : ℝ) ≤ 4))
  have c4 := Fv_cont.mono (Set.Icc_subset_Icc (by norm_num : (9 / 4 : ℝ) ≤ 13 / 4) le_rfl)
  obtain ⟨x1, hx1, e1⟩ := intermediate_value_Ioo' (by norm_num) c1
    (show K ∈ Set.Ioo (Fv (5 / 2)) (Fv (9 / 4)) from ⟨by linarith [Fv_b], by linarith [Fv_a]⟩)
  obtain ⟨x2, hx2, e2⟩ := intermediate_value_Ioo (by norm_num) c2
    (show K ∈ Set.Ioo (Fv (5 / 2)) (Fv (14 / 5)) from ⟨by linarith [Fv_b], by linarith [Fv_c]⟩)
  obtain ⟨x3, hx3, e3⟩ := intermediate_value_Ioo' (by norm_num) c3
    (show K ∈ Set.Ioo (Fv (13 / 4)) (Fv (14 / 5)) from ⟨by linarith [Fv_d], by linarith [Fv_c]⟩)
  obtain ⟨x4, hx4, e4⟩ := intermediate_value_Ioo (by norm_num) c4
    (show K ∈ Set.Ioo (Fv (13 / 4)) (Fv 4) from ⟨by linarith [Fv_d], by linarith [Fv_e]⟩)
  obtain ⟨a1, b1⟩ := hx1
  obtain ⟨a2, b2⟩ := hx2
  obtain ⟨a3, b3⟩ := hx3
  obtain ⟨a4, b4⟩ := hx4
  refine ⟨![x1, x2, x3, x4], ?_, ?_, ?_⟩
  · have hm : StrictMono ![x1, x2, x3, x4] := by
      refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
      fin_cases i <;> simp <;> linarith
    exact hm.injective
  · intro j; fin_cases j <;> simp <;> constructor <;> linarith
  · intro j; fin_cases j <;> simpa

theorem Kav_bounds [DecidableRel G96.Adj] : 0 ≤ Kav ∧ Kav ≤ 4 := by
  have hu : ∀ l : Vtx ≃ Fin (Fintype.card Vtx), UnitWeighting G96 (skewR G96 l) :=
    fun l => unitWeighting_skewR _ l.injective
  have hle : ∀ l : Vtx ≃ Fin (Fintype.card Vtx), 0 ≤ cst (onCycle (skewR G96 l)) ∧
      cst (onCycle (skewR G96 l)) ≤ 4 := fun l => by
    rcases cst_unit (fun v => congrFun (sqw_unit (hu l).old.old.old) v) with e | e <;> rw [e] <;>
      norm_num
  have hN : (0 : ℝ) < (Fintype.card Vtx).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hcard : (Fintype.card (Vtx ≃ Fin (Fintype.card Vtx)) : ℝ) = (Fintype.card Vtx).factorial := by
    rw [Fintype.card_equiv (Fintype.equivFin _)]
  constructor
  · exact mul_nonneg (inv_nonneg.mpr hN.le) (Finset.sum_nonneg fun l _ => (hle l).1)
  · rw [Kav, inv_mul_le_iff₀ hN]
    calc ∑ l : Vtx ≃ Fin (Fintype.card Vtx), cst (onCycle (skewR G96 l))
        ≤ ∑ _l : Vtx ≃ Fin (Fintype.card Vtx), (4 : ℝ) := Finset.sum_le_sum fun l _ => (hle l).2
      _ = (Fintype.card Vtx).factorial * 4 := by
        rw [Finset.sum_const, card_univ, nsmul_eq_mul, hcard]

theorem nmat_shift {V : Type*} [Fintype V] [DecidableEq V] (X : Matrix V V ℝ) (a b : ℂ) (v : V → ℂ) :
    nmat (fun _ => a) X *ᵥ v = nmat (fun _ => b) X *ᵥ v + (a - b) • v := by
  ext u
  simp only [nmat_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **Four eigenvectors.** -/
theorem four_eigen [DecidableRel G96.Adj] {W : Matrix Vtx Vtx ℝ}
    (hav : ∀ x : ℂ, (nmat (fun _ => x) W).det = avgDet G96 x) :
    ∃ (r : Fin 4 → ℝ) (v : Fin 4 → Vtx → ℂ), Function.Injective r ∧ (∀ j, β < r j) ∧
      (∀ j, v j ≠ 0) ∧
      ∀ j, nmat (fun _ => (β : ℂ)) W *ᵥ v j = ((β - r j : ℝ) : ℂ) • v j := by
  obtain ⟨hK0, hK4⟩ := Kav_bounds
  obtain ⟨r, hr, hb, hf⟩ := four_roots hK0 hK4
  have hβ : β < 9 / 4 := by
    have := β_sq
    nlinarith [β_pos]
  have hdet : ∀ j, (nmat (fun _ => ((r j : ℝ) : ℂ)) W).det = 0 := fun j => by
    obtain ⟨h0, h1, h2⟩ := facts_I (hb j).1.le
    rw [hav, avg_core h0 h1 h2]
    change _ * ((Fv (r j) - Kav : ℝ) : ℂ) = 0
    rw [hf j, sub_self]; simp
  have hv : ∀ j, ∃ w : Vtx → ℂ, w ≠ 0 ∧ nmat (fun _ => ((r j : ℝ) : ℂ)) W *ᵥ w = 0 :=
    fun j => Matrix.exists_mulVec_eq_zero_iff.mpr (hdet j)
  choose v hv0 hv1 using hv
  refine ⟨r, v, hr, fun j => by linarith [(hb j).1], hv0, fun j => ?_⟩
  rw [nmat_shift W (β : ℂ) ((r j : ℝ) : ℂ), hv1 j, zero_add]
  push_cast; rfl

end LabelAverage.Mira96
