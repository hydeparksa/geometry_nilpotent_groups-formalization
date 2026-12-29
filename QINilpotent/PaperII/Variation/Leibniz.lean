module

public import QINilpotent.PaperII.Variation.Contact

/-! In weight equal to the sum of the input weights the
derivatives of the coefficients disappear. Thus the diagonal of
the linearised differential is a graded derivation. -/
@[expose] public section
namespace QINilpotent.PaperII.Variation
open Module NNReal MeasureTheory Filter Topology Metric Set Weak Cartan
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    [FiniteDimensional ℝ L]
    {Ω : Set G} {k : Test e Ω →ₗ[ℝ] L}

structure GradedDerivation (e : ExpChart G L) (i : V →ₗ[ℝ] L) (A : L →L[ℝ] L) : Prop where
  layer : ∀ j x, x ∈ stratum e i j → A x ∈ stratum e i j
  leibniz : ∀ x y, A (e.ad x y) = e.ad (A x) y + e.ad x (A y)

def Stationary (e : ExpChart G L) (i : V →ₗ[ℝ] L) (P : (L →L[ℝ] L) → ℝ) :=
  ∀ A, GradedDerivation e i A → fderiv ℝ P (ContinuousLinearMap.id ℝ L) A = 0

noncomputable def diagonal (A : L →L[ℝ] L) :=
  ∑ j ∈ Finset.range c,
    (H.layer j).toContinuousLinearMap.comp (A.comp (H.layer j).toContinuousLinearMap)

theorem diagonal_apply (A : L →L[ℝ] L) {j : ℕ} {x : L} (hx : x ∈ stratum e i j) :
    diagonal H A x = H.layer j (A x) := by
  by_cases hj : j < c
  · change ContinuousLinearMap.apply ℝ L x (diagonal H A) = _
    rw [diagonal,map_sum,Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj)]
    · change H.layer j (A (H.layer j x)) = _
      rw [H.layer_eq hx]
    · intro l _ hl
      change H.layer l (A (H.layer l x)) = 0
      rw [H.layer_zero hl.symm hx,map_zero,map_zero]
  · rw [H.higher_zero (le_of_not_gt hj),Submodule.mem_bot] at hx
    simp [hx]

theorem Contact.on_layers (h : Contact H k) (ζ : Test e Ω) {p q : ℕ} {x y : L}
    (hx : x ∈ stratum e i p) (hy : y ∈ stratum e i q) :
    let A := diagonal H (differential H k ζ)
    A (e.ad x y) = e.ad (A x) y + e.ad x (A y) := by
  dsimp only
  rw [diagonal_apply H _ (H.ad_mem hx hy),diagonal_apply H _ hx,diagonal_apply H _ hy,
    differential_bracket,map_sub,map_add,map_add,map_neg,
    h.upper H hy _ (by omega : q < p+q+1),h.upper H hx _ (by omega : p < p+q+1),
    component_bracket H (q := q) hx,show p+q+1 = q+p+1 by omega,component_bracket H (q := p) hy,
    ExpChart.ad_skew H.smooth y,neg_zero,zero_add,zero_add,sub_neg_eq_add,add_comm]

theorem Contact.graded (h : Contact H k) (ζ : Test e Ω) :
    GradedDerivation e i (diagonal H (differential H k ζ)) := by
  constructor
  · intro j x hx
    rw [diagonal_apply H _ hx]
    exact H.layer_mem _ _
  · intro x y
    induction x using H.layer_induction with
    | zero => simp
    | add x z a b => simp only [map_add,add_apply,a,b]; abel
    | mem p x hx =>
      induction y using H.layer_induction with
      | zero => simp
      | add y z a b => simp only [map_add,a,b]; abel
      | mem q y hy => exact h.on_layers H ζ hx hy

theorem Contact.stationary (h : Contact H k) (ζ : Test e Ω) {P : (L →L[ℝ] L) → ℝ}
    (hp : HomologyTest e D P) (hs : Stationary e i P) :
    fderiv ℝ P (ContinuousLinearMap.id ℝ L)
      (k.comp ((testField H.smooth Ω).flip ζ)).toContinuousLinearMap = 0 := by
  have off := hp.off_diagonal H
    (differential H k ζ - diagonal H (differential H k ζ)) (by
      intro j x hx
      rw [sub_apply,diagonal_apply H _ hx,map_sub,H.layer_eq (H.layer_mem _ _),sub_self])
  rw [map_sub,hs _ (h.graded H ζ),sub_zero,differential,map_sub,hp.inner H,
    sub_zero,map_neg,neg_eq_zero] at off
  exact off

end QINilpotent.PaperII.Variation
