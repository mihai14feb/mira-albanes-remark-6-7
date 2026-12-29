import MiraAlbanes.Mira96.Graph

/-!
# The first resonance: every tip weight has square one
-/

open Matrix Finset Module

namespace LabelAverage.Mira96

variable [DecidableRel G96.Adj]

theorem rig_of_avg {W : Matrix Vtx Vtx ℝ} (h : Weighting G96 W)
    (hav : ∀ x : ℂ, (nmat (fun _ => x) W).det = avgDet G96 x) : Rig W := by
  have hu : ∀ l : Vtx ≃ Fin (Fintype.card Vtx), UnitWeighting G96 (skewR G96 l) :=
    fun l => unitWeighting_skewR _ l.injective
  have h1 : ∀ c : Σ u : Mid, Fin (tips u), (fun _ : Vtx => ((1 : ℝ) : ℂ)) (Sum.inr c) ≠ 0 :=
    fun _ => by simp
  have h30 := transfer G96 h.skew hav 1
    (Fintype.card (Σ b : Base, Fin (arms b)) - Fintype.card Base) fun l => by
      rw [(hu l).toWeighting.isPend.finrank_nker _ h1]
      have := (hu l).old.isPend.card_le (D1 1 (skewR G96 l)) fun c => by
        rw [D1_inr (hu l).rig]; simp [yy]
      exact Nat.sub_le_iff_le_add.mpr this
  rw [h.isPend.finrank_nker _ h1] at h30
  have hres := h.old.isPend.resonant (D1 1 W) (fun b => by rcases b with b | b <;> simp [arms])
    (Nat.sub_le_iff_le_add.mp h30)
  intro c
  have e := hres c
  rw [D1_eq] at e
  have e2 : (1 : ℝ) - bsum W (Sum.inr c) / 1 = 0 := by exact_mod_cast e
  linarith

end LabelAverage.Mira96
