import MiraAlbanes.Conjecture66
import MiraAlbanes.ExactSupport

/-!
# Checks on the statements

The definitions are tested on the one-edge graph, both theorems are restated with all project definitions written out,
and the build fails if a theorem uses a nonstandard axiom.
-/

open Matrix LabelAverage

/-- For a single edge the average is `x ^ 2 - 1`. -/
example (x : ℂ) : avgDet (⊤ : SimpleGraph (Fin 2)) x = x ^ 2 - 1 := by
  have h : ∀ l : Fin 2 ≃ Fin (Fintype.card (Fin 2)),
      (x • (1 : Matrix (Fin 2) (Fin 2) ℂ) + Complex.I • skewAdj (⊤ : SimpleGraph (Fin 2)) l).det
        = x ^ 2 - 1 := by
    intro l
    have h01 : l 0 ≠ l 1 := fun h => by simpa using l.injective h
    rcases lt_or_gt_of_ne h01 with h | h
    · simp [det_fin_two, skewAdj, h, h.not_gt]
      ring
    · simp [det_fin_two, skewAdj, h, h.not_gt]
      ring
  unfold avgDet
  rw [Finset.sum_congr rfl fun l _ => h l]
  simp [Fintype.card_equiv (Equiv.refl (Fin 2))]
  ring

/-- info: 'LabelAverage.conjecture_6_6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LabelAverage.conjecture_6_6

/-- Conjecture 6.6 in terms of Mathlib definitions only. -/
example {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (x : ℂ)
    (hx : ((Fintype.card V).factorial : ℂ)⁻¹ * ∑ l : V ≃ Fin (Fintype.card V),
      (x • (1 : Matrix V V ℂ) + Complex.I • Matrix.of (fun u v =>
        if G.Adj u v then (if l u < l v then (1 : ℂ) else if l v < l u then -1 else 0) else 0)).det
          = 0) : x.im = 0 :=
  conjecture_6_6 G x hx

/-- The counterexample to Remark 6.7 with exact support, in terms of Mathlib definitions only. -/
example : ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
    Fintype.card V = 1646 ∧
    ¬ ∃ X : Matrix V V ℝ, Xᵀ = -X ∧ (∀ u v, X u v ≠ 0 ↔ G.Adj u v) ∧
      ∀ x : ℂ, (x • (1 : Matrix V V ℂ) + Complex.I • X.map (fun r => (r : ℂ))).det =
        ((Fintype.card V).factorial : ℂ)⁻¹ * ∑ l : V ≃ Fin (Fintype.card V),
          (x • (1 : Matrix V V ℂ) + Complex.I • Matrix.of (fun u v =>
            if G.Adj u v then (if l u < l v then (1 : ℂ) else if l v < l u then -1 else 0)
              else 0)).det :=
  exact_support_counterexample

/-- info: 'LabelAverage.exact_support_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LabelAverage.exact_support_counterexample
