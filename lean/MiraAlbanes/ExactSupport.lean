import MiraAlbanes.CoreMain

/-!
# Remark 6.7 with exact support: a counterexample

There is a graph on 1646 vertices, obtained from a 6-cycle by attaching pendant vertices in four rounds, for which the
average of `det (x + i B)` over all vertex labellings is not `det (x + i X)` for any real skew-symmetric matrix `X`
that is nonzero exactly on the edges.
-/

open Matrix Finset

namespace LabelAverage

/-- The counterexample: four layers of pendant vertices over the 6-cycle. -/
abbrev G1646 : SimpleGraph (W0 MM) := tower MM (SimpleGraph.cycleGraph 6)

theorem card_W0 : Fintype.card (W0 MM) = 1646 := by
  have h : ∀ {A : Type} [Fintype A] (m : A → ℕ),
      Fintype.card (Cor A m) = Fintype.card A + ∑ a, m a := fun m => by
    simp [Cor, Fintype.card_sum, Fintype.card_sigma]
  have h3 : Fintype.card (W3 MM) = 26 := by
    rw [h]; simp [MM, Fin.sum_univ_succ]
  have h2 : Fintype.card (W2 MM) = 104 := by
    rw [h]; simp only [sum_const, card_univ, h3]; rfl
  have h1 : Fintype.card (W1 MM) = 416 := by
    rw [h]; simp only [sum_const, card_univ, h2]; rfl
  have hn : ∑ u, n0 MM u = 1230 := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have k1 : ∑ v, n0 MM (Sum.inl (Sum.inl (Sum.inl v))) = 0 := Finset.sum_eq_zero fun _ _ => rfl
    have k2 : ∑ c, n0 MM (Sum.inl (Sum.inl (Sum.inr c))) = 20 * 3 := by
      rw [Finset.sum_congr rfl fun c _ => show n0 MM (Sum.inl (Sum.inl (Sum.inr c))) = 3 from rfl]
      simp only [sum_const, card_univ, Fintype.card_sigma, Fintype.card_fin]; rfl
    have k3 : ∑ c, n0 MM (Sum.inl (Sum.inr c)) = 78 * 3 := by
      rw [Finset.sum_congr rfl fun c _ => show n0 MM (Sum.inl (Sum.inr c)) = 3 from rfl]
      simp only [sum_const, card_univ, Fintype.card_sigma, Fintype.card_fin, h3]; rfl
    have k4 : ∑ c, n0 MM (Sum.inr c) = 312 * 3 := by
      rw [Finset.sum_congr rfl fun c _ => show n0 MM (Sum.inr c) = 3 from rfl]
      simp only [sum_const, card_univ, Fintype.card_sigma, Fintype.card_fin, h2]; rfl
    rw [k1, k2, k3, k4]
  rw [h, h1, hn]

/-- The six vertices of the cycle. -/
def cyc (v : Fin 6) : W0 MM := Sum.inl (Sum.inl (Sum.inl (Sum.inl v)))

theorem cyc_injective : Function.Injective cyc := fun u v h => by
  simpa [cyc] using h

/-- Every order of the cycle vertices comes from a labelling. -/
theorem exists_labelling (σ : Equiv.Perm (Fin 6)) :
    ∃ l : W0 MM ≃ Fin (Fintype.card (W0 MM)), ∀ v, (l (cyc v) : ℕ) = σ v := by
  classical
  have h6 : 6 ≤ Fintype.card (W0 MM) := by
    simpa using Fintype.card_le_of_injective cyc cyc_injective
  let e := Fintype.equivFin (W0 MM)
  let p : Fin 6 → Fin (Fintype.card (W0 MM)) := fun v => e (cyc v)
  let q : Fin 6 → Fin (Fintype.card (W0 MM)) := fun v => Fin.castLE h6 (σ v)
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

/-- The restriction of a matrix to the cycle. -/
abbrev onCycle (Y : Matrix (W0 MM) (W0 MM) ℝ) : Matrix (Fin 6) (Fin 6) ℝ := old (old (old (old Y)))

/-- A sum of zeros and fours in which both values occur is strictly between the two extremes. -/
theorem sum_strictly_between {ι : Type*} [Fintype ι] {f : ι → ℝ} (h : ∀ i, f i = 0 ∨ f i = 4)
    (h0 : ∃ i, f i = 0) (h4 : ∃ i, f i = 4) :
    0 < ∑ i, f i ∧ ∑ i, f i < (Fintype.card ι : ℝ) * 4 := by
  obtain ⟨i0, h0⟩ := h0
  obtain ⟨i4, h4⟩ := h4
  constructor
  · refine Finset.sum_pos' (fun i _ => ?_) ⟨i4, mem_univ _, by rw [h4]; norm_num⟩
    rcases h i with e | e <;> rw [e]
    norm_num
  · have h5 : ∑ _i : ι, (4 : ℝ) = (Fintype.card ι : ℝ) * 4 := by
      rw [Finset.sum_const, card_univ, nsmul_eq_mul]
    rw [← h5]
    refine Finset.sum_lt_sum (fun i _ => ?_) ⟨i0, mem_univ _, by rw [h0]; norm_num⟩
    rcases h i with e | e <;> rw [e]
    norm_num

theorem sqw_unit {X : Matrix (Fin 6) (Fin 6) ℝ} (h : UnitWeighting (SimpleGraph.cycleGraph 6) X) :
    sqw X = fun _ => 1 := by
  funext v
  fin_cases v
  · exact h.sq 0 1 (by decide)
  · exact h.sq 1 2 (by decide)
  · exact h.sq 2 3 (by decide)
  · exact h.sq 3 4 (by decide)
  · exact h.sq 4 5 (by decide)
  · exact h.sq 5 0 (by decide)

theorem Phi_sub (d z : Fin 6 → ℝ) (K : ℝ) : Phi d z K = Phi d z 0 - K := by simp [Phi]

variable [DecidableRel G1646.Adj]

theorem onCycle_skewR {l : W0 MM ≃ Fin (Fintype.card (W0 MM))} {σ : Equiv.Perm (Fin 6)}
    (hl : ∀ v, (l (cyc v) : ℕ) = σ v) (u v : Fin 6) (h : (SimpleGraph.cycleGraph 6).Adj u v) :
    onCycle (skewR G1646 l) u v = if σ u < σ v then 1 else -1 := by
  have h1 : G1646.Adj (cyc u) (cyc v) := h
  have h2 : l (cyc u) < l (cyc v) ↔ σ u < σ v := by
    rw [Fin.lt_def, Fin.lt_def, hl, hl]
  have h3 : l (cyc v) < l (cyc u) ↔ σ v < σ u := by
    rw [Fin.lt_def, Fin.lt_def, hl, hl]
  change skewR G1646 l (cyc u) (cyc v) = _
  have hne : σ u ≠ σ v := σ.injective.ne h.ne
  simp only [skewR, h1, ite_true, h2, h3]
  rcases lt_or_gt_of_ne hne with h4 | h4
  · simp [h4]
  · simp [h4, h4.not_gt]

theorem exists_cst_eq_four : ∃ l : W0 MM ≃ Fin (Fintype.card (W0 MM)),
    cst (onCycle (skewR G1646 l)) = 4 := by
  obtain ⟨l, hl⟩ := exists_labelling (Equiv.refl _)
  refine ⟨l, ?_⟩
  rw [cst, onCycle_skewR hl 0 1 (by decide), onCycle_skewR hl 2 3 (by decide),
    onCycle_skewR hl 4 5 (by decide), onCycle_skewR hl 1 2 (by decide),
    onCycle_skewR hl 3 4 (by decide), onCycle_skewR hl 5 0 (by decide)]
  rw [ite_eq_left (by decide), ite_eq_left (by decide), ite_eq_left (by decide), ite_eq_left (by decide),
    ite_eq_left (by decide), ite_eq_right (by decide)]
  norm_num

theorem exists_cst_eq_zero : ∃ l : W0 MM ≃ Fin (Fintype.card (W0 MM)),
    cst (onCycle (skewR G1646 l)) = 0 := by
  obtain ⟨l, hl⟩ := exists_labelling (Equiv.swap 4 5)
  refine ⟨l, ?_⟩
  rw [cst, onCycle_skewR hl 0 1 (by decide), onCycle_skewR hl 2 3 (by decide),
    onCycle_skewR hl 4 5 (by decide), onCycle_skewR hl 1 2 (by decide),
    onCycle_skewR hl 3 4 (by decide), onCycle_skewR hl 5 0 (by decide)]
  rw [ite_eq_left (by decide), ite_eq_left (by decide), ite_eq_right (by decide), ite_eq_left (by decide),
    ite_eq_left (by decide), ite_eq_right (by decide)]
  norm_num

/-- The determinant of a weighting with rigid layers, on the real line. -/
theorem det_G1646 {Y : Matrix (W0 MM) (W0 MM) ℝ} (h : Weighting G1646 Y) (h1 : R1 Y) (h2 : R2 Y)
    (h3 : R3 Y) {x : ℝ} (hx : x ≠ 0) (hx1 : g x ≠ 0) (hx2 : g (g x) ≠ 0) (hx3 : g (g (g x)) ≠ 0) :
    (nmat (fun _ => (x : ℂ)) Y).det =
      ((x : ℂ) ^ Fintype.card (Σ u, Fin (n0 MM u)) * (g x : ℂ) ^ Fintype.card (Σ _ : W2 MM, Fin 3) *
        (g (g x) : ℂ) ^ Fintype.card (Σ _ : W3 MM, Fin 3) *
        (g (g (g x)) : ℂ) ^ Fintype.card (Σ b, Fin (MM b))) *
      (Phi (fun v => x - bsum (old Y) (Sum.inl (Sum.inl v)) / g x
        - bsum (old (old Y)) (Sum.inl v) / g (g x) - bsum (old (old (old Y))) v / g (g (g x)))
        (sqw (onCycle Y)) (cst (onCycle Y)) : ℂ) := by
  rw [det_tower h h1 h2 h3 hx hx1 hx2 hx3, ← det_core h.old.old.old.old,
    funext (D4_eq h1 h2 h3 x)]

/-- No weighting of the graph has the average determinant. -/
theorem no_weighting {X : Matrix (W0 MM) (W0 MM) ℝ} (h : Weighting G1646 X)
    (hav : ∀ x : ℂ, (nmat (fun _ => x) X).det = avgDet G1646 x) : False := by
  have hm : ∀ b, 3 ≤ MM b := by decide
  obtain ⟨h1, h2, h3⟩ := rigid hm h hav
  have hu : ∀ l : W0 MM ≃ Fin (Fintype.card (W0 MM)), UnitWeighting G1646 (skewR G1646 l) :=
    fun l => unitWeighting_skewR _ l.injective
  set N : ℝ := ((Fintype.card (W0 MM)).factorial : ℝ) with hN
  have hNpos : 0 < N := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hcard : (Fintype.card (W0 MM ≃ Fin (Fintype.card (W0 MM))) : ℝ) = N := by
    rw [hN, Fintype.card_equiv (Fintype.equivFin _)]
  set K' : ℝ := N⁻¹ * ∑ l : W0 MM ≃ Fin (Fintype.card (W0 MM)), cst (onCycle (skewR G1646 l)) with hK'
  have hcore := core (b1 := fun v => bsum (old X) (Sum.inl (Sum.inl v)))
    (b2 := fun v => bsum (old (old X)) (Sum.inl v)) (h := bsum (old (old (old X))))
    (z := sqw (onCycle X)) (K := cst (onCycle X)) (K' := K')
    (fun v => h.old.bsum_pos (by norm_num)) (fun v => h.old.old.bsum_pos (by norm_num)) (by
      intro x hx hx1 hx2 hx3
      have e := hav (x : ℂ)
      rw [avgDet_eq, det_G1646 h h1 h2 h3 hx hx1 hx2 hx3] at e
      have e2 : ∀ l : W0 MM ≃ Fin (Fintype.card (W0 MM)), _ := fun l =>
        det_G1646 (hu l).toWeighting (hu l).R1 (hu l).R2 (hu l).R3 hx hx1 hx2 hx3
      simp only [e2] at e
      rw [← Finset.mul_sum, mul_left_comm] at e
      have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx
      have hx1' : (g x : ℂ) ≠ 0 := by exact_mod_cast hx1
      have hx2' : (g (g x) : ℂ) ≠ 0 := by exact_mod_cast hx2
      have hx3' : (g (g (g x)) : ℂ) ≠ 0 := by exact_mod_cast hx3
      have e3 := mul_left_cancel₀ (by simp [hx', hx1', hx2', hx3']) e
      have e4 : ∀ l : W0 MM ≃ Fin (Fintype.card (W0 MM)),
          Phi (fun v => x - bsum (old (skewR G1646 l)) (Sum.inl (Sum.inl v)) / g x
            - bsum (old (old (skewR G1646 l))) (Sum.inl v) / g (g x)
            - bsum (old (old (old (skewR G1646 l)))) v / g (g (g x)))
            (sqw (onCycle (skewR G1646 l))) (cst (onCycle (skewR G1646 l))) =
          Phi (fun v => x - 3 / g x - 3 / g (g x) - (MM v : ℝ) / g (g (g x))) (fun _ => 1) 0
            - cst (onCycle (skewR G1646 l)) := by
        intro l
        rw [sqw_unit (hu l).old.old.old.old, Phi_sub]
        congr 2
        funext v
        rw [(hu l).old.bsum_eq, (hu l).old.old.bsum_eq, (hu l).old.old.old.bsum_eq]
        norm_num
      simp only [e4] at e3
      have e5 : Phi (fun v => x - bsum (old X) (Sum.inl (Sum.inl v)) / g x
            - bsum (old (old X)) (Sum.inl v) / g (g x)
            - bsum (old (old (old X))) v / g (g (g x))) (sqw (onCycle X)) (cst (onCycle X)) =
          N⁻¹ * ∑ l : W0 MM ≃ Fin (Fintype.card (W0 MM)),
            (Phi (fun v => x - 3 / g x - 3 / g (g x) - (MM v : ℝ) / g (g (g x))) (fun _ => 1) 0
              - cst (onCycle (skewR G1646 l))) := by
        apply Complex.ofReal_injective
        rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_sum, hN, Complex.ofReal_natCast]
        exact e3
      rw [e5, Phi_sub _ _ K', Finset.sum_sub_distrib, Finset.sum_const, card_univ, nsmul_eq_mul, hcard,
        mul_sub, inv_mul_cancel_left₀ hNpos.ne'])
  obtain ⟨hz, hK⟩ := hcore
  have hle : ∀ l : W0 MM ≃ Fin (Fintype.card (W0 MM)), cst (onCycle (skewR G1646 l)) = 0 ∨
      cst (onCycle (skewR G1646 l)) = 4 := fun l =>
    cst_unit fun v => congrFun (sqw_unit (hu l).old.old.old.old) v
  obtain ⟨l0, hl0⟩ := exists_cst_eq_zero
  obtain ⟨l4, hl4⟩ := exists_cst_eq_four
  obtain ⟨hpos, hlt⟩ := sum_strictly_between hle ⟨l0, hl0⟩ ⟨l4, hl4⟩
  rw [hcard] at hlt
  have hK0 : 0 < K' := mul_pos (inv_pos.mpr hNpos) hpos
  have hK4 : K' < 4 := by
    rw [hK', inv_mul_lt_iff₀ hNpos]; exact hlt
  rcases cst_unit hz with h | h <;> rw [hK] at h <;> linarith

omit [DecidableRel G1646.Adj] in
/-- **Remark 6.7, exact support: the answer is no.** For some graph on 1646 vertices, no real
skew-symmetric matrix that is nonzero exactly on the edges satisfies `det (x + i X) = avgDet G x`. -/
theorem exact_support_counterexample :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      Fintype.card V = 1646 ∧
      ¬ ∃ X : Matrix V V ℝ, Xᵀ = -X ∧ (∀ u v, X u v ≠ 0 ↔ G.Adj u v) ∧
        ∀ x : ℂ, (x • (1 : Matrix V V ℂ) + Complex.I • X.map (fun r => (r : ℂ))).det = avgDet G x := by
  classical
  refine ⟨W0 MM, inferInstance, inferInstance, G1646, inferInstance, card_W0, ?_⟩
  rintro ⟨X, hX, hs, hav⟩
  refine no_weighting (X := X) ⟨fun u v => ?_, hs⟩ fun x => ?_
  · have := congrFun (congrFun hX v) u
    simpa using this
  · rw [nmat_const]; exact hav x

end LabelAverage
