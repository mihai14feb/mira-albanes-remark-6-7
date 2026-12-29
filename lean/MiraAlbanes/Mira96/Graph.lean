import MiraAlbanes.ExactSupport

/-!
# The 96-vertex graph

A 6-cycle `0, …, 5`; three centres at each of the marks `0` and `1`; three arms `u - p - q` at each
cycle vertex and four at each centre.
-/

open Matrix Finset Module


namespace LabelAverage.Mira96

/-- Centres at the cycle vertices. -/
def marks : Fin 6 → ℕ := ![3, 3, 0, 0, 0, 0]
/-- The cycle and the centres. -/
abbrev Base := Cor (Fin 6) marks
/-- Arms at the base vertices. -/
def arms : Base → ℕ := Sum.elim (fun _ => 3) (fun _ => 4)
/-- The base and the inner arm vertices `p`. -/
abbrev Mid := Cor Base arms
/-- One tip `q` at every inner arm vertex. -/
def tips : Mid → ℕ := Sum.elim (fun _ => 0) (fun _ => 1)
/-- All 96 vertices. -/
abbrev Vtx := Cor Mid tips

/-- The counterexample. -/
abbrev G96 : SimpleGraph Vtx := cor (cor (cor (SimpleGraph.cycleGraph 6) marks) arms) tips

theorem card_cor {A : Type} [Fintype A] (m : A → ℕ) :
    Fintype.card (Cor A m) = Fintype.card A + ∑ a, m a := by
  simp [Cor, Fintype.card_sum, Fintype.card_sigma]

theorem sum_marks : ∑ v, marks v = 6 := by simp [marks, Fin.sum_univ_succ]

theorem card_base : Fintype.card Base = 12 := by rw [card_cor, sum_marks]; simp

theorem sum_arms : ∑ b, arms b = 42 := by
  rw [Fintype.sum_sum_type]
  simp only [arms, Sum.elim_inl, Sum.elim_inr, sum_const, card_univ, Fintype.card_fin,
    Fintype.card_sigma, sum_marks, smul_eq_mul]

theorem card_mid : Fintype.card Mid = 54 := by rw [card_cor, card_base, sum_arms]

theorem card_arms : Fintype.card (Σ b : Base, Fin (arms b)) = 42 := by
  rw [Fintype.card_sigma]; simp only [Fintype.card_fin]; exact sum_arms

theorem sum_tips : ∑ u, tips u = 42 := by
  rw [Fintype.sum_sum_type]
  simp only [tips, Sum.elim_inl, Sum.elim_inr, Finset.sum_const_zero, Finset.sum_const, card_univ,
    smul_eq_mul, mul_one, zero_add, card_arms]

theorem card_vtx : Fintype.card Vtx = 96 := by rw [card_cor, card_mid, sum_tips]

theorem card_tips : Fintype.card (Σ u : Mid, Fin (tips u)) = 42 := by
  rw [Fintype.card_sigma]; simp only [Fintype.card_fin]; exact sum_tips

theorem card_centres : Fintype.card (Σ v : Fin 6, Fin (marks v)) = 6 := by
  rw [Fintype.card_sigma]; simp only [Fintype.card_fin]; exact sum_marks

/-- `x - 1 / x`. -/
noncomputable def yy (x : ℝ) : ℝ := x - 1 / x

section Reduce

variable {X : Matrix Vtx Vtx ℝ}

/-- The diagonal on `Mid` after removing the tips. -/
noncomputable def D1 (x : ℝ) (X : Matrix Vtx Vtx ℝ) : Mid → ℂ := red (fun _ => (x : ℂ)) X
/-- The diagonal on the base after removing the arms. -/
noncomputable def D2 (x : ℝ) (X : Matrix Vtx Vtx ℝ) : Base → ℂ := red (D1 x X) (old X)

/-- The tips are rigid: every `X p q` has square one. -/
def Rig (X : Matrix Vtx Vtx ℝ) : Prop := ∀ c : Σ b : Base, Fin (arms b), bsum X (Sum.inr c) = 1

theorem bsum_inl (b : Base) : bsum X (Sum.inl b) = 0 :=
  Finset.sum_eq_zero fun i _ => absurd i.2 (by simp [tips])

theorem D1_eq (x : ℝ) (u : Mid) : D1 x X u = ((x - bsum X u / x : ℝ) : ℂ) := by
  rw [D1, red_const fun _ => rfl]; push_cast; rfl

theorem D1_inl (x : ℝ) (b : Base) : D1 x X (Sum.inl b) = (x : ℂ) := by
  rw [D1_eq, bsum_inl]; simp

theorem D1_inr (h1 : Rig X) (x : ℝ) (c) : D1 x X (Sum.inr c) = (yy x : ℂ) := by
  rw [D1_eq, h1 c, yy]

theorem D2_eq (h1 : Rig X) (x : ℝ) (b : Base) :
    D2 x X b = ((x - bsum (old X) b / yy x : ℝ) : ℂ) := by
  rw [D2, red_const fun c => D1_inr h1 x c, D1_inl]; push_cast; rfl

theorem _root_.LabelAverage.UnitWeighting.rig (h : UnitWeighting G96 X) : Rig X := fun c => by
  rw [h.bsum_eq]; norm_num [tips]

theorem _root_.LabelAverage.UnitWeighting.bsum_old (h : UnitWeighting G96 X) (b : Base) :
    bsum (old X) b = arms b := h.old.bsum_eq b

theorem fr_D2 (h : Weighting G96 X) (h1 : Rig X) {x : ℝ} (hx : x ≠ 0) (hy : yy x ≠ 0) :
    finrank ℂ (nker (fun _ => (x : ℂ)) X) = finrank ℂ (nker (D2 x X) (old (old X))) := by
  rw [h.isPend.finrank_nker (fun _ => (x : ℂ)) fun _ => by exact_mod_cast hx]
  exact h.old.isPend.finrank_nker _ fun c => by
    change D1 x X (Sum.inr c) ≠ 0
    rw [D1_inr h1]; exact_mod_cast hy

theorem det_D2 (h : Weighting G96 X) (h1 : Rig X) {x : ℝ} (hx : x ≠ 0) (hy : yy x ≠ 0) :
    (nmat (fun _ => (x : ℂ)) X).det =
      (x : ℂ) ^ 42 * (yy x : ℂ) ^ 42 * (nmat (D2 x X) (old (old X))).det := by
  have c0 : ∀ c : Σ u : Mid, Fin (tips u), (fun _ : Vtx => (x : ℂ)) (Sum.inr c) ≠ 0 := fun _ => by
    change (x : ℂ) ≠ 0
    exact_mod_cast hx
  have c1 : ∀ c, D1 x X (Sum.inr c) ≠ 0 := fun c => by rw [D1_inr h1]; exact_mod_cast hy
  rw [h.isPend.det_eq _ c0]
  change _ * (nmat (D1 x X) (old X)).det = _
  rw [h.old.isPend.det_eq _ c1]
  change _ * (_ * (nmat (D2 x X) (old (old X))).det) = _
  simp only [D1_inr h1, prod_const, card_univ, card_tips, card_arms]
  ring

end Reduce

/-- The cycle vertices. -/
def cyc (v : Fin 6) : Vtx := Sum.inl (Sum.inl (Sum.inl v))

theorem cyc_injective : Function.Injective cyc := fun u v h => by simpa [cyc] using h

/-- The restriction of a matrix to the cycle. -/
abbrev onCycle (Y : Matrix Vtx Vtx ℝ) : Matrix (Fin 6) (Fin 6) ℝ := old (old (old Y))

end LabelAverage.Mira96
