import MiraAlbanes.Mira96.Res1
import MiraAlbanes.Mira96.AMGM
import MiraAlbanes.Mira96.NegB
import MiraAlbanes.Mira96.Interp

/-!
# Remark 6.7 with exact support: a counterexample on 96 vertices

A 6-cycle with three centres at each of two adjacent vertices, three arms `u - p - q` at every cycle vertex
and four at every centre. No real skew-symmetric matrix that is nonzero exactly on the edges has
`det (x + i X)` equal to the average of `det (x + i B)` over all vertex labellings.

The proof follows the 96-vertex note: the first resonance at `1` fixes the tip weights, the two moments at
`1` and the inequality between the means bound the arm sums, the second resonance at `√5` forces at least
five resonant centres, four negative eigenvalues and a projection exclude exactly five, and interpolation
on the cycle reduces the remaining case to the algebra of the 1646-vertex counterexample.
-/

open Matrix Finset Module

namespace LabelAverage.Mira96

/-- Every order of the cycle vertices comes from a labelling. -/
theorem exists_labelling96 (σ : Equiv.Perm (Fin 6)) :
    ∃ l : Vtx ≃ Fin (Fintype.card Vtx), ∀ v, (l (cyc v) : ℕ) = σ v := by
  classical
  have h6 : 6 ≤ Fintype.card Vtx := by
    simpa using Fintype.card_le_of_injective cyc cyc_injective
  let e := Fintype.equivFin Vtx
  let p : Fin 6 → Fin (Fintype.card Vtx) := fun v => e (cyc v)
  let q : Fin 6 → Fin (Fintype.card Vtx) := fun v => Fin.castLE h6 (σ v)
  have hp : Function.Injective p := e.injective.comp cyc_injective
  have hq : Function.Injective q := (Fin.castLE_injective h6).comp σ.injective
  let E : {x // x ∈ Set.range p} ≃ {x // x ∈ Set.range q} :=
    (Equiv.ofInjective p hp).symm.trans (Equiv.ofInjective q hq)
  refine ⟨e.trans E.extendSubtype, fun v => ?_⟩
  have h1 : E.extendSubtype (p v) = E ⟨p v, v, rfl⟩ :=
    Equiv.extendSubtype_apply_of_mem E (p v) ⟨v, rfl⟩
  have h2 : (Equiv.ofInjective p hp).symm ⟨p v, v, rfl⟩ = v :=
    (Equiv.ofInjective p hp).symm_apply_apply v
  change ((E.extendSubtype (p v) : Fin _) : ℕ) = _
  rw [h1]
  change ((Equiv.ofInjective q hq ((Equiv.ofInjective p hp).symm ⟨p v, v, rfl⟩)).1 : ℕ) = _
  rw [h2]
  change ((q v : Fin _) : ℕ) = _
  simp [q]

variable [DecidableRel G96.Adj]

theorem onCycle_skewR96 {l : Vtx ≃ Fin (Fintype.card Vtx)} {σ : Equiv.Perm (Fin 6)}
    (hl : ∀ v, (l (cyc v) : ℕ) = σ v) (u v : Fin 6) (h : (SimpleGraph.cycleGraph 6).Adj u v) :
    onCycle (skewR G96 l) u v = if σ u < σ v then 1 else -1 := by
  have h1 : G96.Adj (cyc u) (cyc v) := h
  have h2 : l (cyc u) < l (cyc v) ↔ σ u < σ v := by
    rw [Fin.lt_def, Fin.lt_def, hl, hl]
  have h3 : l (cyc v) < l (cyc u) ↔ σ v < σ u := by
    rw [Fin.lt_def, Fin.lt_def, hl, hl]
  change skewR G96 l (cyc u) (cyc v) = _
  have hne : σ u ≠ σ v := σ.injective.ne h.ne
  simp only [skewR, h1, ite_true, h2, h3]
  rcases lt_or_gt_of_ne hne with h4 | h4
  · simp [h4]
  · simp [h4, h4.not_gt]

theorem exists_cst_eq_four96 : ∃ l : Vtx ≃ Fin (Fintype.card Vtx),
    cst (onCycle (skewR G96 l)) = 4 := by
  obtain ⟨l, hl⟩ := exists_labelling96 (Equiv.refl _)
  refine ⟨l, ?_⟩
  rw [cst, onCycle_skewR96 hl 0 1 (by decide), onCycle_skewR96 hl 2 3 (by decide),
    onCycle_skewR96 hl 4 5 (by decide), onCycle_skewR96 hl 1 2 (by decide),
    onCycle_skewR96 hl 3 4 (by decide), onCycle_skewR96 hl 5 0 (by decide)]
  rw [ite_eq_left (by decide), ite_eq_left (by decide), ite_eq_left (by decide),
    ite_eq_left (by decide), ite_eq_left (by decide), ite_eq_right (by decide)]
  norm_num

theorem exists_cst_eq_zero96 : ∃ l : Vtx ≃ Fin (Fintype.card Vtx),
    cst (onCycle (skewR G96 l)) = 0 := by
  obtain ⟨l, hl⟩ := exists_labelling96 (Equiv.swap 4 5)
  refine ⟨l, ?_⟩
  rw [cst, onCycle_skewR96 hl 0 1 (by decide), onCycle_skewR96 hl 2 3 (by decide),
    onCycle_skewR96 hl 4 5 (by decide), onCycle_skewR96 hl 1 2 (by decide),
    onCycle_skewR96 hl 3 4 (by decide), onCycle_skewR96 hl 5 0 (by decide)]
  rw [ite_eq_left (by decide), ite_eq_left (by decide), ite_eq_right (by decide),
    ite_eq_left (by decide), ite_eq_left (by decide), ite_eq_right (by decide)]
  norm_num

theorem Kav_strict : 0 < Kav ∧ Kav < 4 := by
  have hu : ∀ l : Vtx ≃ Fin (Fintype.card Vtx), UnitWeighting G96 (skewR G96 l) :=
    fun l => unitWeighting_skewR _ l.injective
  have hle : ∀ l : Vtx ≃ Fin (Fintype.card Vtx), cst (onCycle (skewR G96 l)) = 0 ∨
      cst (onCycle (skewR G96 l)) = 4 := fun l =>
    cst_unit fun v => congrFun (sqw_unit (hu l).old.old.old) v
  obtain ⟨l0, hl0⟩ := exists_cst_eq_zero96
  obtain ⟨l4, hl4⟩ := exists_cst_eq_four96
  obtain ⟨hpos, hlt⟩ := sum_strictly_between hle ⟨l0, hl0⟩ ⟨l4, hl4⟩
  have hN : (0 : ℝ) < (Fintype.card Vtx).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hcard : (Fintype.card (Vtx ≃ Fin (Fintype.card Vtx)) : ℝ) = (Fintype.card Vtx).factorial := by
    rw [Fintype.card_equiv (Fintype.equivFin _)]
  rw [hcard] at hlt
  exact ⟨mul_pos (inv_pos.mpr hN) hpos, by rw [Kav, inv_mul_lt_iff₀ hN]; exact hlt⟩

/-- **No weighting of the 96-vertex graph has the average determinant.** -/
theorem no_weighting96 {W : Matrix Vtx Vtx ℝ} (h : Weighting G96 W)
    (hav : ∀ x : ℂ, (nmat (fun _ => x) W).det = avgDet G96 x) : False := by
  have h1 := rig_of_avg h hav
  have hb : ∀ u, 0 < bsum (old W) u := fun u =>
    h.old.bsum_pos (by rcases u with u | u <;> simp [arms])
  have hb0 : ∀ u : Base, 0 < (arms u : ℝ) := fun u => by rcases u with u | u <;> simp [arms]
  obtain ⟨m1, m2⟩ := moments h h1 hav
  obtain ⟨hp, hs⟩ := real_moments hb hb0 m1 m2
  rw [prod_arms] at hp
  rw [sum_inv_arms] at hs
  obtain ⟨h5, hfive⟩ := second h hav h1
  have h6 : (Rs W).card ≤ 6 := (card_le_univ _).trans (by rw [card_centres])
  have hle : ∀ u, bsum (old W) u ≤ 4 := by
    obtain ⟨S, hS, hSc⟩ := Finset.exists_subset_card_eq h5
    refine le_four (bsum (old W)) hb (S.image Sum.inr) ?_ ?_ card_base hp hs
    · intro u hu
      obtain ⟨c, hc, rfl⟩ := mem_image.mp hu
      exact (mem_filter.mp (hS hc)).2
    · rw [card_image_of_injective _ Sum.inr_injective, hSc]
  rcases (show (Rs W).card = 5 ∨ (Rs W).card = 6 by omega) with e5 | e6
  · obtain ⟨g, hg, hg2⟩ := hfive e5
    have hd1 : ∀ c, D1 β W (Sum.inr c) ≠ 0 := fun c => by
      rw [D1_inr h1]; exact_mod_cast yy_β_pos.ne'
    have hm := h.old.isPend.pext_mem hd1 hg
    have hf := h.isPend.pext_mem (d := fun _ => (β : ℂ))
      (fun _ => by exact_mod_cast β_pos.ne') hm
    exact not_five h hav h1 hle hf (by simpa [cyc] using hg2)
  · have hall : ∀ c, bsum (old W) (Sum.inr c) = 4 := by
      have hR : Rs W = univ := eq_univ_of_card _ (by rw [e6, card_centres])
      intro c
      have hc : c ∈ Rs W := by rw [hR]; exact mem_univ c
      exact (mem_filter.mp hc).2
    have h2 : BRig W := by
      intro u
      rcases u with v | c
      · rw [cycle_three hb hall hp hs v]; simp [arms]
      · rw [hall c]; simp [arms]
    have key : ∀ A t : ℝ, t ≠ 0 →
        Phi (fun v => A - t * (3 + bsum (old (old W)) v / 3)) (sqw (onCycle W)) (cst (onCycle W)) =
          Phi (fun v => A - t * (MM v : ℝ)) (fun _ => 1) Kav := by
      intro A t _
      have := plane h hav h1 h2 (A - 3 * t) (t / 3)
      have e1 : (fun v => A - 3 * t - t / 3 * bsum (old (old W)) v) =
          fun v => A - t * (3 + bsum (old (old W)) v / 3) := by
        funext v; ring
      have e2 : (fun v => A - 3 * t - t / 3 * (marks v : ℝ)) = fun v => A - t * (MM v : ℝ) := by
        funext v; fin_cases v <;> simp [marks, MM] <;> ring
      rw [e1, e2] at this
      exact this
    obtain ⟨hz, hK⟩ := core_algebra key
    obtain ⟨k0, k4⟩ := Kav_strict
    rcases cst_unit hz with e | e <;> rw [hK] at e <;> linarith

end LabelAverage.Mira96

namespace LabelAverage

/-- **Remark 6.7, exact support: the answer is no, already on 96 vertices.** For some graph on 96
vertices, no real skew-symmetric matrix that is nonzero exactly on the edges satisfies
`det (x + i X) = avgDet G x`. -/
theorem exact_support_counterexample96 :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      Fintype.card V = 96 ∧
      ¬ ∃ X : Matrix V V ℝ, Xᵀ = -X ∧ (∀ u v, X u v ≠ 0 ↔ G.Adj u v) ∧
        ∀ x : ℂ, (x • (1 : Matrix V V ℂ) + Complex.I • X.map (fun r => (r : ℂ))).det = avgDet G x := by
  classical
  refine ⟨Mira96.Vtx, inferInstance, inferInstance, Mira96.G96, inferInstance, Mira96.card_vtx, ?_⟩
  rintro ⟨X, hX, hs, hav⟩
  refine Mira96.no_weighting96 (W := X) ⟨fun u v => ?_, hs⟩ fun x => ?_
  · have := congrFun (congrFun hX v) u
    simpa using this
  · rw [nmat_const]; exact hav x

end LabelAverage
