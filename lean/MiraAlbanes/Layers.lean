import MiraAlbanes.Transfer

open Matrix Finset Module

namespace LabelAverage

/-- The graph `G` with `m a` pendant vertices attached to every vertex `a`. -/
def cor {A : Type*} (G : SimpleGraph A) (m : A → ℕ) : SimpleGraph (Cor A m) where
  Adj u v := match u, v with
    | Sum.inl a, Sum.inl b => G.Adj a b
    | Sum.inl a, Sum.inr c => a = c.1
    | Sum.inr c, Sum.inl a => a = c.1
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨by
    rintro (a | c) (b | c') h
    · exact G.adj_symm h
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨by
    rintro (a | c) h
    · exact G.loopless.irrefl a h
    · exact h⟩

/-- `X` is a real skew-symmetric matrix that is nonzero exactly on the edges of `G`. -/
structure Weighting {V : Type*} (G : SimpleGraph V) (X : Matrix V V ℝ) : Prop where
  skew : ∀ u v, X u v = -X v u
  supp : ∀ u v, X u v ≠ 0 ↔ G.Adj u v

/-- All weights are `1` or `-1`. -/
structure UnitWeighting {V : Type*} (G : SimpleGraph V) (X : Matrix V V ℝ) : Prop
    extends Weighting G X where
  sq : ∀ u v, G.Adj u v → X u v ^ 2 = 1

theorem unitWeighting_skewR {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] {α : Type*}
    [LinearOrder α] {l : V → α} (hl : Function.Injective l) : UnitWeighting G (skewR G l) where
  skew := skewR_skew G l
  supp u v := by
    by_cases h : G.Adj u v
    · rcases lt_or_gt_of_ne (hl.ne h.ne) with h1 | h1 <;> simp [skewR, h, h1, h1.not_gt]
    · simp [skewR, h]
  sq u v h := by
    rcases lt_or_gt_of_ne (hl.ne h.ne) with h1 | h1 <;> simp [skewR, h, h1, h1.not_gt]

/-- Restriction to the old vertices. -/
abbrev old {A : Type*} {m : A → ℕ} (X : Matrix (Cor A m) (Cor A m) ℝ) : Matrix A A ℝ :=
  X.submatrix Sum.inl Sum.inl

section Cor

variable {A : Type*} {G : SimpleGraph A} {m : A → ℕ} {X : Matrix (Cor A m) (Cor A m) ℝ}

theorem Weighting.isPend (h : Weighting (cor G m) X) : IsPend X where
  skew := h.skew
  inr_inr c c' := by
    by_contra h0
    exact (h.supp _ _).mp h0
  inl_inr a c := h.supp _ _

theorem Weighting.old (h : Weighting (cor G m) X) : Weighting G (old X) where
  skew _ _ := h.skew _ _
  supp _ _ := h.supp _ _

theorem UnitWeighting.old (h : UnitWeighting (cor G m) X) : UnitWeighting G (old X) where
  toWeighting := h.toWeighting.old
  sq _ _ hab := h.sq _ _ hab

/-- The sum of the squared weights from `a` to its pendant vertices. -/
def bsum (X : Matrix (Cor A m) (Cor A m) ℝ) (a : A) : ℝ :=
  ∑ i, X (Sum.inl a) (Sum.inr ⟨a, i⟩) ^ 2

theorem UnitWeighting.bsum_eq (h : UnitWeighting (cor G m) X) (a : A) : bsum X a = m a := by
  have : ∀ i : Fin (m a), X (Sum.inl a) (Sum.inr ⟨a, i⟩) ^ 2 = 1 := fun i => h.sq _ _ rfl
  simp [bsum, this]

theorem Weighting.bsum_pos (h : Weighting (cor G m) X) {a : A} (ha : 0 < m a) : 0 < bsum X a := by
  have h1 : ∀ i : Fin (m a), 0 < X (Sum.inl a) (Sum.inr ⟨a, i⟩) ^ 2 := fun i => by
    have h0 : X (Sum.inl a) (Sum.inr ⟨a, i⟩) ≠ 0 := (h.supp _ _).mpr rfl
    positivity
  have : Nonempty (Fin (m a)) := ⟨⟨0, ha⟩⟩
  exact Finset.sum_pos (fun i _ => h1 i) univ_nonempty

theorem red_const {d : Cor A m → ℂ} {t : ℂ} (h : ∀ c, d (Sum.inr c) = t) (a : A) :
    red d X a = d (Sum.inl a) - (bsum X a : ℂ) / t := by
  simp [red, h, bsum, Finset.sum_div]

end Cor

/-- `x - 3 / x`. -/
noncomputable def g (x : ℝ) : ℝ := x - 3 / x

theorem exists_g_eq (y : ℝ) : ∃ p, 0 < p ∧ g p = y := by
  have h1 : 0 ≤ y ^ 2 + 12 := by positivity
  have h2 := Real.sq_sqrt h1
  have h3 : |y| < √(y ^ 2 + 12) := (Real.lt_sqrt (abs_nonneg y)).mpr (by rw [sq_abs]; linarith)
  have h4 : 0 < y + √(y ^ 2 + 12) := by linarith [neg_abs_le y]
  refine ⟨(y + √(y ^ 2 + 12)) / 2, by positivity, ?_⟩
  rw [g]
  field_simp
  nlinarith

theorem g_neg_div {p : ℝ} (hp : p ≠ 0) : g (-3 / p) = g p := by
  rw [g, g]; field_simp; ring

theorem eq_three {p b : ℝ} (hp : p ≠ 0) (h : p - b / p = -3 / p - b / (-3 / p)) : b = 3 := by
  have h1 : (p ^ 2 + 3) * (3 - b) = 0 := by
    field_simp at h
    linarith
  rcases mul_eq_zero.mp h1 with h2 | h2
  · nlinarith [sq_nonneg p]
  · linarith

section Tower

variable {B : Type*} (m : B → ℕ)

/-- Number of leaves in the last layer: none at the core, three elsewhere. -/
def n0 : Cor (Cor (Cor B m) fun _ => 3) (fun _ => 3) → ℕ
  | Sum.inl (Sum.inl (Sum.inl _)) => 0
  | _ => 3

abbrev W3 := Cor B m
abbrev W2 := Cor (W3 m) fun _ => 3
abbrev W1 := Cor (W2 m) fun _ => 3
abbrev W0 := Cor (W1 m) (n0 m)

/-- The four layers of pendant vertices over `G`. -/
def tower (G : SimpleGraph B) : SimpleGraph (W0 m) :=
  cor (cor (cor (cor G m) fun _ => 3) fun _ => 3) (n0 m)

variable {m} {G : SimpleGraph B} [Fintype B] [DecidableEq B] {Y : Matrix (W0 m) (W0 m) ℝ}

noncomputable def D1 (x : ℝ) (Y : Matrix (W0 m) (W0 m) ℝ) : W1 m → ℂ := red (fun _ => (x : ℂ)) Y
noncomputable def D2 (x : ℝ) (Y : Matrix (W0 m) (W0 m) ℝ) : W2 m → ℂ := red (D1 x Y) (old Y)
noncomputable def D3 (x : ℝ) (Y : Matrix (W0 m) (W0 m) ℝ) : W3 m → ℂ := red (D2 x Y) (old (old Y))
noncomputable def D4 (x : ℝ) (Y : Matrix (W0 m) (W0 m) ℝ) : B → ℂ :=
  red (D3 x Y) (old (old (old Y)))

/-- The new vertices of each layer have the same sums as in the unit weighting. -/
def R1 (Y : Matrix (W0 m) (W0 m) ℝ) : Prop := ∀ c, bsum Y (Sum.inr c) = 3
def R2 (Y : Matrix (W0 m) (W0 m) ℝ) : Prop :=
  ∀ c, bsum Y (Sum.inl (Sum.inr c)) = 3 ∧ bsum (old Y) (Sum.inr c) = 3
def R3 (Y : Matrix (W0 m) (W0 m) ℝ) : Prop :=
  ∀ c, bsum Y (Sum.inl (Sum.inl (Sum.inr c))) = 3 ∧ bsum (old Y) (Sum.inl (Sum.inr c)) = 3 ∧
    bsum (old (old Y)) (Sum.inr c) = 3

omit [Fintype B] [DecidableEq B] in
theorem D1_eq (x : ℝ) (u : W1 m) : D1 x Y u = ((x - bsum Y u / x : ℝ) : ℂ) := by
  rw [D1, red_const fun _ => rfl]; push_cast; rfl

omit [Fintype B] [DecidableEq B] in
theorem D1_inr (h1 : R1 Y) (x : ℝ) (c) : D1 x Y (Sum.inr c) = (g x : ℂ) := by
  rw [D1_eq, h1 c, g]

omit [Fintype B] [DecidableEq B] in
theorem D2_eq (h1 : R1 Y) (x : ℝ) (u : W2 m) :
    D2 x Y u = ((x - bsum Y (Sum.inl u) / x - bsum (old Y) u / g x : ℝ) : ℂ) := by
  rw [D2, red_const fun c => D1_inr h1 x c, D1_eq]; push_cast; rfl

omit [Fintype B] [DecidableEq B] in
theorem D2_inr (h1 : R1 Y) (h2 : R2 Y) (x : ℝ) (c) : D2 x Y (Sum.inr c) = (g (g x) : ℂ) := by
  rw [D2_eq h1, (h2 c).1, (h2 c).2]; rfl

omit [Fintype B] [DecidableEq B] in
theorem D3_eq (h1 : R1 Y) (h2 : R2 Y) (x : ℝ) (u : W3 m) :
    D3 x Y u = ((x - bsum Y (Sum.inl (Sum.inl u)) / x - bsum (old Y) (Sum.inl u) / g x
      - bsum (old (old Y)) u / g (g x) : ℝ) : ℂ) := by
  rw [D3, red_const fun c => D2_inr h1 h2 x c, D2_eq h1]; push_cast; rfl

omit [Fintype B] [DecidableEq B] in
theorem D3_inr (h1 : R1 Y) (h2 : R2 Y) (h3 : R3 Y) (x : ℝ) (c) :
    D3 x Y (Sum.inr c) = (g (g (g x)) : ℂ) := by
  rw [D3_eq h1 h2, (h3 c).1, (h3 c).2.1, (h3 c).2.2]; rfl

omit [Fintype B] [DecidableEq B] in
theorem D4_eq (h1 : R1 Y) (h2 : R2 Y) (h3 : R3 Y) (x : ℝ) (v : B) :
    D4 x Y v = ((x - bsum (old Y) (Sum.inl (Sum.inl v)) / g x
      - bsum (old (old Y)) (Sum.inl v) / g (g x)
      - bsum (old (old (old Y))) v / g (g (g x)) : ℝ) : ℂ) := by
  have h0 : bsum Y (Sum.inl (Sum.inl (Sum.inl v))) = 0 :=
    Finset.sum_eq_zero fun i _ => absurd i.2 (Nat.not_lt_zero _)
  rw [D4, red_const fun c => D3_inr h1 h2 h3 x c, D3_eq h1 h2, h0]
  push_cast; simp

omit [Fintype B] [DecidableEq B] in
theorem UnitWeighting.R1 (h : UnitWeighting (tower m G) Y) : R1 Y := fun c => by
  rw [h.bsum_eq]; norm_num [n0]

omit [Fintype B] [DecidableEq B] in
theorem UnitWeighting.R2 (h : UnitWeighting (tower m G) Y) : R2 Y := fun c => by
  rw [h.bsum_eq, h.old.bsum_eq]; norm_num [n0]

omit [Fintype B] [DecidableEq B] in
theorem UnitWeighting.R3 (h : UnitWeighting (tower m G) Y) : R3 Y := fun c => by
  rw [h.bsum_eq, h.old.bsum_eq, h.old.old.bsum_eq]; norm_num [n0]

theorem fr1 (h : Weighting (tower m G) Y) {x : ℝ} (hx : x ≠ 0) :
    finrank ℂ (nker (fun _ => (x : ℂ)) Y) = finrank ℂ (nker (D1 x Y) (old Y)) :=
  h.isPend.finrank_nker (fun _ => (x : ℂ)) fun _ => by
    change (x : ℂ) ≠ 0
    exact_mod_cast hx

theorem fr2 (h : Weighting (tower m G) Y) (h1 : R1 Y) {x : ℝ} (hx : x ≠ 0) (hx1 : g x ≠ 0) :
    finrank ℂ (nker (fun _ => (x : ℂ)) Y) = finrank ℂ (nker (D2 x Y) (old (old Y))) := by
  rw [fr1 h hx]
  exact h.old.isPend.finrank_nker _ fun c => by rw [D1_inr h1]; exact_mod_cast hx1

theorem fr3 (h : Weighting (tower m G) Y) (h1 : R1 Y) (h2 : R2 Y) {x : ℝ} (hx : x ≠ 0)
    (hx1 : g x ≠ 0) (hx2 : g (g x) ≠ 0) :
    finrank ℂ (nker (fun _ => (x : ℂ)) Y) = finrank ℂ (nker (D3 x Y) (old (old (old Y)))) := by
  rw [fr2 h h1 hx hx1]
  exact h.old.old.isPend.finrank_nker _ fun c => by rw [D2_inr h1 h2]; exact_mod_cast hx2

variable [DecidableRel (tower m G).Adj]

/-- Every weighting with the average determinant has the unit sums at all new vertices. -/
theorem rigid (hm : ∀ b, 3 ≤ m b) (h : Weighting (tower m G) Y)
    (hav : ∀ x : ℂ, (nmat (fun _ => x) Y).det = avgDet (tower m G) x) : R1 Y ∧ R2 Y ∧ R3 Y := by
  have hu : ∀ l : W0 m ≃ Fin (Fintype.card (W0 m)), UnitWeighting (tower m G) (skewR (tower m G) l) :=
    fun l => unitWeighting_skewR _ l.injective
  have hs : g √3 = 0 := by
    have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    rw [g]; field_simp; nlinarith
  have hs0 : (0 : ℝ) < √3 := by positivity
  have hs3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  -- layer 1
  have res1 : ∀ x : ℝ, x ≠ 0 → g x = 0 → ∀ c, D1 x Y (Sum.inr c) = 0 := by
    intro x hx hgx
    refine h.old.isPend.resonant (D1 x Y) (fun _ => le_rfl) ?_
    have := transfer (tower m G) h.skew hav x
      (Fintype.card (Σ _ : W2 m, Fin 3) - Fintype.card (W2 m)) fun l => by
        rw [fr1 (hu l).toWeighting hx]
        have := (hu l).old.isPend.card_le (D1 x (skewR (tower m G) l)) fun c => by
          rw [D1_inr (hu l).R1, hgx]; simp
        exact Nat.sub_le_iff_le_add.mpr this
    rw [fr1 h hx] at this
    exact Nat.sub_le_iff_le_add.mp this
  have r1 : R1 Y := by
    intro c
    have h1 := res1 √3 hs0.ne' hs c
    rw [D1_eq] at h1
    have h2 : √3 - bsum Y (Sum.inr c) / √3 = 0 := by exact_mod_cast h1
    field_simp at h2
    nlinarith
  -- layer 2
  have res2 : ∀ x : ℝ, x ≠ 0 → g x ≠ 0 → g (g x) = 0 → ∀ c, D2 x Y (Sum.inr c) = 0 := by
    intro x hx hx1 hgx
    refine h.old.old.isPend.resonant (D2 x Y) (fun _ => le_rfl) ?_
    have := transfer (tower m G) h.skew hav x
      (Fintype.card (Σ _ : W3 m, Fin 3) - Fintype.card (W3 m)) fun l => by
        rw [fr2 (hu l).toWeighting (hu l).R1 hx hx1]
        have := (hu l).old.old.isPend.card_le (D2 x (skewR (tower m G) l)) fun c => by
          rw [D2_inr (hu l).R1 (hu l).R2, hgx]; simp
        exact Nat.sub_le_iff_le_add.mpr this
    rw [fr2 h r1 hx hx1] at this
    exact Nat.sub_le_iff_le_add.mp this
  have r2 : R2 Y := by
    intro c
    obtain ⟨p, hp, hgp⟩ := exists_g_eq √3
    have hq : (-3 : ℝ) / p ≠ 0 := by simp [hp.ne']
    have e1 := res2 p hp.ne' (by rw [hgp]; exact hs0.ne') (by rw [hgp, hs]) c
    have e2 := res2 (-3 / p) hq (by rw [g_neg_div hp.ne', hgp]; exact hs0.ne')
      (by rw [g_neg_div hp.ne', hgp, hs]) c
    rw [D2_eq r1] at e1 e2
    rw [g_neg_div hp.ne', hgp] at e2
    rw [hgp] at e1
    replace e1 := Complex.ofReal_eq_zero.mp e1
    replace e2 := Complex.ofReal_eq_zero.mp e2
    have h3 : bsum Y (Sum.inl (Sum.inr c)) = 3 := eq_three hp.ne' (by linarith)
    refine ⟨h3, ?_⟩
    rw [h3] at e1
    have h4 : √3 - bsum (old Y) (Sum.inr c) / √3 = 0 := by
      have : p - 3 / p = √3 := hgp
      linarith
    field_simp at h4
    nlinarith
  -- layer 3
  have res3 : ∀ x : ℝ, x ≠ 0 → g x ≠ 0 → g (g x) ≠ 0 → g (g (g x)) = 0 →
      ∀ c, D3 x Y (Sum.inr c) = 0 := by
    intro x hx hx1 hx2 hgx
    refine h.old.old.old.isPend.resonant (D3 x Y) hm ?_
    have := transfer (tower m G) h.skew hav x
      (Fintype.card (Σ b : B, Fin (m b)) - Fintype.card B) fun l => by
        rw [fr3 (hu l).toWeighting (hu l).R1 (hu l).R2 hx hx1 hx2]
        have := (hu l).old.old.old.isPend.card_le (D3 x (skewR (tower m G) l)) fun c => by
          rw [D3_inr (hu l).R1 (hu l).R2 (hu l).R3, hgx]; simp
        exact Nat.sub_le_iff_le_add.mpr this
    rw [fr3 h r1 r2 hx hx1 hx2] at this
    exact Nat.sub_le_iff_le_add.mp this
  have r3 : R3 Y := by
    intro c
    -- for a value `q` of `g x` with `g q = √3`
    have key : ∀ q : ℝ, q ≠ 0 → g q = √3 → bsum Y (Sum.inl (Sum.inl (Sum.inr c))) = 3 ∧
        q - bsum (old Y) (Sum.inl (Sum.inr c)) / q - bsum (old (old Y)) (Sum.inr c) / √3 = 0 := by
      intro q hq hgq
      obtain ⟨p, hp, hgp⟩ := exists_g_eq q
      have hp' : (-3 : ℝ) / p ≠ 0 := by simp [hp.ne']
      have e1 := res3 p hp.ne' (by rwa [hgp]) (by rw [hgp, hgq]; exact hs0.ne')
        (by rw [hgp, hgq, hs]) c
      have e2 := res3 (-3 / p) hp' (by rwa [g_neg_div hp.ne', hgp])
        (by rw [g_neg_div hp.ne', hgp, hgq]; exact hs0.ne')
        (by rw [g_neg_div hp.ne', hgp, hgq, hs]) c
      rw [D3_eq r1 r2] at e1 e2
      rw [g_neg_div hp.ne', hgp, hgq] at e2
      rw [hgp, hgq] at e1
      replace e1 := Complex.ofReal_eq_zero.mp e1
      replace e2 := Complex.ofReal_eq_zero.mp e2
      have h3 : bsum Y (Sum.inl (Sum.inl (Sum.inr c))) = 3 := eq_three hp.ne' (by linarith)
      refine ⟨h3, ?_⟩
      rw [h3] at e1
      have : p - 3 / p = q := hgp
      linarith
    obtain ⟨q, hq, hgq⟩ := exists_g_eq √3
    have hq' : (-3 : ℝ) / q ≠ 0 := by simp [hq.ne']
    obtain ⟨k1, k2⟩ := key q hq.ne' hgq
    obtain ⟨-, k3⟩ := key (-3 / q) hq' (by rw [g_neg_div hq.ne', hgq])
    have h4 : bsum (old Y) (Sum.inl (Sum.inr c)) = 3 := eq_three hq.ne' (by linarith)
    refine ⟨k1, h4, ?_⟩
    rw [h4] at k2
    have h5 : √3 - bsum (old (old Y)) (Sum.inr c) / √3 = 0 := by
      have : q - 3 / q = √3 := hgq
      linarith
    field_simp at h5
    nlinarith
  exact ⟨r1, r2, r3⟩

/-- Reduction of the determinant to the core. -/
theorem det_tower (h : Weighting (tower m G) Y) (h1 : R1 Y) (h2 : R2 Y) (h3 : R3 Y) {x : ℝ}
    (hx : x ≠ 0) (hx1 : g x ≠ 0) (hx2 : g (g x) ≠ 0) (hx3 : g (g (g x)) ≠ 0) :
    (nmat (fun _ => (x : ℂ)) Y).det =
      ((x : ℂ) ^ Fintype.card (Σ u, Fin (n0 m u)) * (g x : ℂ) ^ Fintype.card (Σ _ : W2 m, Fin 3) *
        (g (g x) : ℂ) ^ Fintype.card (Σ _ : W3 m, Fin 3) *
        (g (g (g x)) : ℂ) ^ Fintype.card (Σ b, Fin (m b))) *
      (nmat (D4 x Y) (old (old (old (old Y))))).det := by
  have c0 : ∀ c : Σ u, Fin (n0 m u), (fun _ : W0 m => (x : ℂ)) (Sum.inr c) ≠ 0 := fun _ => by
    change (x : ℂ) ≠ 0
    exact_mod_cast hx
  have c1 : ∀ c, D1 x Y (Sum.inr c) ≠ 0 := fun c => by rw [D1_inr h1]; exact_mod_cast hx1
  have c2 : ∀ c, D2 x Y (Sum.inr c) ≠ 0 := fun c => by rw [D2_inr h1 h2]; exact_mod_cast hx2
  have c3 : ∀ c, D3 x Y (Sum.inr c) ≠ 0 := fun c => by rw [D3_inr h1 h2 h3]; exact_mod_cast hx3
  rw [h.isPend.det_eq _ c0]
  change _ * (nmat (D1 x Y) (old Y)).det = _
  rw [h.old.isPend.det_eq _ c1]
  change _ * (_ * (nmat (D2 x Y) (old (old Y))).det) = _
  rw [h.old.old.isPend.det_eq _ c2]
  change _ * (_ * (_ * (nmat (D3 x Y) (old (old (old Y)))).det)) = _
  rw [h.old.old.old.isPend.det_eq _ c3]
  change _ * (_ * (_ * (_ * (nmat (D4 x Y) (old (old (old (old Y))))).det))) = _
  simp only [D1_inr h1, D2_inr h1 h2, D3_inr h1 h2 h3, prod_const, card_univ]
  ring

end Tower

end LabelAverage
