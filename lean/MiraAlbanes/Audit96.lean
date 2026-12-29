import MiraAlbanes.ExactSupport96

/-!
# Checks on the 96-vertex statement

The theorem is restated with the project definitions written out, the graph is shown to be connected, and
the build fails if a theorem uses a nonstandard axiom.
-/

open Matrix LabelAverage

theorem LabelAverage.cor_connected {A : Type*} {G : SimpleGraph A} {m : A → ℕ} (hG : G.Connected) :
    (cor G m).Connected := by
  let hom : G →g cor G m := ⟨Sum.inl, fun h => h⟩
  have hinl : ∀ a b, (cor G m).Reachable (Sum.inl a) (Sum.inl b) := fun a b =>
    (hG.preconnected a b).map hom
  have hinr : ∀ c : Σ a, Fin (m a), (cor G m).Reachable (Sum.inr c) (Sum.inl c.1) := fun c =>
    SimpleGraph.Adj.reachable (show (cor G m).Adj (Sum.inr c) (Sum.inl c.1) from rfl)
  haveI : Nonempty (Cor A m) := ⟨Sum.inl hG.nonempty.some⟩
  refine ⟨fun u v => ?_⟩
  rcases u with a | c <;> rcases v with b | d
  · exact hinl a b
  · exact (hinl a d.1).trans (hinr d).symm
  · exact (hinr c).trans (hinl c.1 b)
  · exact (hinr c).trans ((hinl _ _).trans (hinr d).symm)

/-- The 96-vertex graph is connected. -/
theorem LabelAverage.Mira96.G96_connected : Mira96.G96.Connected :=
  cor_connected (cor_connected (cor_connected (SimpleGraph.connected_cycleGraph_add_one (n := 5))))

/-- The counterexample on 96 vertices, in terms of Mathlib definitions only, with connectivity. -/
example : ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
    Fintype.card V = 96 ∧ G.Connected ∧
    ¬ ∃ X : Matrix V V ℝ, Xᵀ = -X ∧ (∀ u v, X u v ≠ 0 ↔ G.Adj u v) ∧
      ∀ x : ℂ, (x • (1 : Matrix V V ℂ) + Complex.I • X.map (fun r => (r : ℂ))).det =
        ((Fintype.card V).factorial : ℂ)⁻¹ * ∑ l : V ≃ Fin (Fintype.card V),
          (x • (1 : Matrix V V ℂ) + Complex.I • Matrix.of (fun u v =>
            if G.Adj u v then (if l u < l v then (1 : ℂ) else if l v < l u then -1 else 0)
              else 0)).det := by
  classical
  refine ⟨Mira96.Vtx, inferInstance, inferInstance, Mira96.G96, inferInstance, Mira96.card_vtx,
    Mira96.G96_connected, ?_⟩
  rintro ⟨X, hX, hs, hav⟩
  refine Mira96.no_weighting96 (W := X) ⟨fun u v => ?_, hs⟩ fun x => ?_
  · have := congrFun (congrFun hX v) u
    simpa using this
  · rw [nmat_const]; exact hav x

/-- The counterexample on 96 vertices as stated in `ExactSupport96`, in terms of Mathlib definitions. -/
example : ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
    Fintype.card V = 96 ∧
    ¬ ∃ X : Matrix V V ℝ, Xᵀ = -X ∧ (∀ u v, X u v ≠ 0 ↔ G.Adj u v) ∧
      ∀ x : ℂ, (x • (1 : Matrix V V ℂ) + Complex.I • X.map (fun r => (r : ℂ))).det =
        ((Fintype.card V).factorial : ℂ)⁻¹ * ∑ l : V ≃ Fin (Fintype.card V),
          (x • (1 : Matrix V V ℂ) + Complex.I • Matrix.of (fun u v =>
            if G.Adj u v then (if l u < l v then (1 : ℂ) else if l v < l u then -1 else 0)
              else 0)).det :=
  exact_support_counterexample96

/-- info: 'LabelAverage.exact_support_counterexample96' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LabelAverage.exact_support_counterexample96

/-- info: 'LabelAverage.Mira96.no_weighting96' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LabelAverage.Mira96.no_weighting96

/-- info: 'LabelAverage.Mira96.G96_connected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LabelAverage.Mira96.G96_connected
