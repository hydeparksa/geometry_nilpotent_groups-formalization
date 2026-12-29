module

public import QINilpotent.PaperI.EstimateFlux.Ordinary

/-! Pass between the ordinary and invariant derivatives. Stability under
all left derivatives and the bracket identity suffice to recover every
direction from the generators. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped ContDiff

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ} [IsTopologicalGroup G]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {u : Family e μ}
    [FiniteDimensional ℝ L] (H : Stratified e δ i c)

theorem D_bracket (x y : L) :
    D (stratifiedLaw H) (e.ad x y) u =
      D (stratifiedLaw H) x (D (stratifiedLaw H) y u) -
      D (stratifiedLaw H) y (D (stratifiedLaw H) x u) := by
  have eq : bracket H.triangular x y = e.ad x y := (ExpChart.ad_deriv_apply H.smooth x y).deriv
  rw [← eq]
  refine funext fun n => LinearMap.ext fun φ => ?_
  simp only [Pi.sub_apply,LinearMap.sub_apply,D_apply,← testField_bracket _ H.triangular,
    map_sub,neg_sub,neg_neg]

variable [MeasurableSpace L] [BorelSpace L] {ν : Measure L} [IsAddHaarMeasure ν]
    {P : (ℕ → Ω → ℝ) → Prop} (C : Costs P)
include C

theorem High.all_directions
    (h : ∀ v : V, High P ν (D (stratifiedLaw H) (i v) u)) (x : L) :
    High P ν (D (stratifiedLaw H) x u) := by
  let R := (highSpace e μ ν C).comap ((D (stratifiedLaw H)).flip u)
  have gen : R = ⊤ := by
    apply H.eq_top
    · exact h
    · intro v y hy
      change High P ν (D _ y u) at hy
      change High P ν (D (stratifiedLaw H) (e.ad _ _) u)
      rw [D_bracket H]
      exact (hy.derivative C H _).sub C ((h v).derivative C H _)
  exact (show x ∈ R by rw [gen]; exact Submodule.mem_top)

theorem High.of_horizontal
    (h : ∀ v : V, High P ν (D (stratifiedLaw H) (i v) u)) : High P ν u := by
  apply High.of_ordinary C
  intro x
  induction x using H.layer_induction with
  | mem m x hx =>
    let f (j : ℕ) (k : Fin (finrank ℝ L)) :=
      act μ (timesTest (coeff_smooth H x j k)) (D (stratifiedLaw H) (axisLayer H j k) u)
    have eq : act μ (ordinary x) u = -(∑ j ∈ Finset.range c, ∑ k, f j k) := by
      refine funext fun n => LinearMap.ext fun φ => ?_
      rw [act_apply,test_frame H hx]
      simp only [_root_.map_sum,Pi.neg_apply,Finset.sum_apply,LinearMap.neg_apply,
        LinearMap.sum_apply,f,act_apply,D_apply,Finset.sum_neg_distrib,neg_neg]
    rw [eq]
    apply High.neg C
    apply High.sum C
    intro j _
    apply High.sum C
    intro k _
    exact (High.all_directions H C h _).times C H (coeff_smooth H _ _ _)
      (coeff_scales H hx j k)
  | zero =>
    have eq : ordinary (e := e) (Ω := univ) (0 : L) = 0 := by
      apply LinearMap.ext
      intro φ
      apply value_ext
      intro x
      rw [ordinary_value,map_zero]
      rfl
    rw [eq,map_zero,LinearMap.zero_apply]
    exact .zero C _
  | add v w a b =>
    have eq : ordinary (e := e) (Ω := univ) (v+w) = ordinary v + ordinary w := by
      apply LinearMap.ext
      intro φ
      apply value_ext
      intro x
      change value _ x = value _ x + value _ x
      rw [ordinary_value,ordinary_value,ordinary_value,map_add]
    rw [eq,map_add,LinearMap.add_apply]
    exact a.add C b

theorem High.of_generators {ι : Type*} (z : Basis ι ℝ V)
    (h : ∀ j, High P ν (D (stratifiedLaw H) (i (z j)) u)) : High P ν u := by
  apply High.of_horizontal H C
  intro v
  let R := (highSpace e μ ν C).comap (((D (stratifiedLaw H)).flip u).comp i)
  have inc : Submodule.span ℝ (range z) ≤ R := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact h j
  rw [z.span_eq] at inc
  exact inc (Submodule.mem_top (x := v))

end QINilpotent.PaperI.Estimates
