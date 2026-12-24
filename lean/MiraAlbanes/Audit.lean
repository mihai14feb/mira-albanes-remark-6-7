import MiraAlbanes.Conjecture66

/-!
# Checks on the statements

The definitions are tested on the one-edge graph, and the build fails if a theorem uses a nonstandard axiom.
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
