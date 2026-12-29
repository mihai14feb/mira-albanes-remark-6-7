import MiraAlbanes.Mira96.Graph

/-!
# Reduction to the 6-cycle when the arm sums are those of the labellings
-/

open Matrix Finset Module

namespace LabelAverage.Mira96

/-- `x - 3 / y`, the cycle diagonal after removing the arms. -/
noncomputable def Vf (x : ℝ) : ℝ := x - 3 / yy x
/-- `x - 4 / y`, the centre diagonal after removing the arms. -/
noncomputable def Yc (x : ℝ) : ℝ := x - 4 / yy x

/-- The arm sums are `3` on the cycle and `4` at the centres. -/
def BRig (W : Matrix Vtx Vtx ℝ) : Prop := ∀ u, bsum (old W) u = arms u

/-- The diagonal on the cycle after removing the centres. -/
noncomputable def D3 (x : ℝ) (W : Matrix Vtx Vtx ℝ) : Fin 6 → ℂ := red (D2 x W) (old (old W))

variable {W : Matrix Vtx Vtx ℝ}

theorem D2_inr' (h1 : Rig W) (h2 : BRig W) (x : ℝ) (c : Σ v : Fin 6, Fin (marks v)) :
    D2 x W (Sum.inr c) = (Yc x : ℂ) := by
  rw [D2_eq h1, h2]; norm_num [arms, Yc]

theorem D2_inl' (h1 : Rig W) (h2 : BRig W) (x : ℝ) (v : Fin 6) :
    D2 x W (Sum.inl v) = (Vf x : ℂ) := by
  rw [D2_eq h1, h2]; norm_num [arms, Vf]

theorem D3_eq (h1 : Rig W) (h2 : BRig W) (x : ℝ) (v : Fin 6) :
    D3 x W v = ((Vf x - bsum (old (old W)) v / Yc x : ℝ) : ℂ) := by
  rw [D3, red_const fun c => D2_inr' h1 h2 x c, D2_inl' h1 h2]; push_cast; rfl

theorem _root_.LabelAverage.UnitWeighting.brig (h : UnitWeighting G96 W) : BRig W := fun u => h.bsum_old u

/-- **The determinant on the cycle.** -/
theorem det_core96 (h : Weighting G96 W) (h1 : Rig W) (h2 : BRig W) {x : ℝ} (hx : x ≠ 0)
    (hy : yy x ≠ 0) (hc : Yc x ≠ 0) :
    (nmat (fun _ => (x : ℂ)) W).det = (x : ℂ) ^ 42 * (yy x : ℂ) ^ 42 * (Yc x : ℂ) ^ 6 *
      (Phi (fun v => Vf x - bsum (old (old W)) v / Yc x) (sqw (onCycle W)) (cst (onCycle W)) : ℂ) := by
  have c2 : ∀ c, D2 x W (Sum.inr c) ≠ 0 := fun c => by
    rw [D2_inr' h1 h2]; exact_mod_cast hc
  rw [det_D2 h h1 hx hy, h.old.old.isPend.det_eq (D2 x W) c2]
  change _ * ((∏ c, D2 x W (Sum.inr c)) * (nmat (D3 x W) (old (old (old W)))).det) = _
  simp only [D2_inr' h1 h2, prod_const, card_univ, card_centres]
  rw [funext (D3_eq h1 h2 x), det_core h.old.old.old]
  ring

theorem marks_bsum (h : UnitWeighting G96 W) (v : Fin 6) : bsum (old (old W)) v = marks v :=
  h.old.old.bsum_eq v

variable [DecidableRel G96.Adj]

/-- The mean constant term of the labellings. -/
noncomputable def Kav : ℝ :=
  ((Fintype.card Vtx).factorial : ℝ)⁻¹ *
    ∑ l : Vtx ≃ Fin (Fintype.card Vtx), cst (onCycle (skewR G96 l))

/-- **The average on the real line.** -/
theorem avg_core {x : ℝ} (hx : x ≠ 0) (hy : yy x ≠ 0) (hc : Yc x ≠ 0) :
    avgDet G96 x = (x : ℂ) ^ 42 * (yy x : ℂ) ^ 42 * (Yc x : ℂ) ^ 6 *
      ((Phi (fun v => Vf x - (marks v : ℝ) / Yc x) (fun _ => 1) 0 - Kav : ℝ) : ℂ) := by
  have hu : ∀ l : Vtx ≃ Fin (Fintype.card Vtx), UnitWeighting G96 (skewR G96 l) :=
    fun l => unitWeighting_skewR _ l.injective
  have hN : ((Fintype.card Vtx).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hcard : (Fintype.card (Vtx ≃ Fin (Fintype.card Vtx)) : ℝ) = (Fintype.card Vtx).factorial := by
    rw [Fintype.card_equiv (Fintype.equivFin _)]
  have e : ∀ l : Vtx ≃ Fin (Fintype.card Vtx), (nmat (fun _ => (x : ℂ)) (skewR G96 l)).det =
      (x : ℂ) ^ 42 * (yy x : ℂ) ^ 42 * (Yc x : ℂ) ^ 6 *
        ((Phi (fun v => Vf x - (marks v : ℝ) / Yc x) (fun _ => 1) 0 -
          cst (onCycle (skewR G96 l)) : ℝ) : ℂ) := by
    intro l
    rw [det_core96 (hu l).toWeighting (hu l).rig (hu l).brig hx hy hc,
      sqw_unit (hu l).old.old.old, Phi_sub]
    simp only [marks_bsum (hu l)]
  have hr : ((Fintype.card Vtx).factorial : ℝ)⁻¹ * ∑ l : Vtx ≃ Fin (Fintype.card Vtx),
      (Phi (fun v => Vf x - (marks v : ℝ) / Yc x) (fun _ => 1) 0 - cst (onCycle (skewR G96 l))) =
      Phi (fun v => Vf x - (marks v : ℝ) / Yc x) (fun _ => 1) 0 - Kav := by
    rw [Kav, Finset.sum_sub_distrib, Finset.sum_const, card_univ, nsmul_eq_mul, hcard, mul_sub,
      ← mul_assoc, inv_mul_cancel₀ hN, one_mul]
  rw [avgDet_eq]
  simp only [e]
  rw [← Finset.mul_sum, mul_left_comm, ← hr]
  push_cast
  rfl

end LabelAverage.Mira96
