module

public import QINilpotent.PaperII.Rows.Horizontal

/-! Lemma mult:leaf, second assertion. Extend each coordinate
by the inverse embedding, average on the left and replace the
differentials one at a time. -/
@[expose] public section
namespace QINilpotent.PaperII.Leaf
open Module Filter Topology Set Metric MeasureTheory NNReal
open MeasureTheory.Measure (IsAddHaarMeasure)
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [FiniteDimensional ℝ V]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → G} {q : G → ℝ} {k l : ℝ≥0} {x : E}
open Weak
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsAddHaarMeasure μ] {a : E → ℝ} {d : ℕ}
open Forms

omit [Group G] [IsTopologicalGroup G] [LocallyCompactSpace G] [IsIsometricSMul G G]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem extend_coordinate (hi : AntilipschitzWith l f) (ξ : E →L[ℝ] ℝ) :
    ∃ (q : G → ℝ) (K : ℝ≥0), LipschitzWith K q ∧ ∀ x, q (f x) = ξ x := by
  have inv := Function.leftInverse_invFun hi.injective
  have t : LipschitzOnWith l (Function.invFun f) (range f) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    rw [inv x,inv y]
    exact hi.le_mul_dist _ _
  obtain ⟨q,hq,p⟩ := (ξ.lipschitzWith.comp_lipschitzOnWith t).extend_real
  refine ⟨q,_,hq,fun x => ?_⟩
  rw [← p (mem_range_self x),Function.comp_apply,inv]

theorem coordinates (H : Stratified e D i c) (hf : LipschitzWith k f)
    (hi : AntilipschitzWith l f) : ApproximatesCoordinates μ (H.horizontal.p ∘ f) := by
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  have : SecondCountableTopology G := e.exp.symm.secondCountableTopology
  intro ξ
  obtain ⟨q,K,hq,eq⟩ := extend_coordinate hi ξ
  obtain ⟨b,sm,lip,t⟩ := left_approx H Measure.haar hq
  have p : LipschitzWith (K*k) ξ := by
    rw [show ⇑ξ = q ∘ f from funext fun x => (eq x).symm]
    exact hq.comp hf
  refine ⟨K*k,fun n => b n ∘ f,p,fun n => (lip n).comp hf,
    fun x => (eq x) ▸ t (f x),fun n => ?_⟩
  obtain ⟨_,u⟩ := H.horizontal.proj_lip
  refine ⟨_,horizontal_local H hf (sm n),?_⟩
  filter_upwards [(u.comp hf).ae_differentiableAt,((lip n).comp hf).ae_differentiableAt]
    with x hx dx using horizontal_chain H hf (sm n) hx dx

theorem mult_leaf_two (H : Stratified e D i c)
    (hf : LipschitzWith k f) (hi : AntilipschitzWith l f)
    (hd : d < finrank ℝ E) (ha : Bounded a)
    (t : ∀ α : Form V d, weakClosed μ (fun x => a x •
      α.compContinuousLinearMap (fderiv ℝ (H.horizontal.p ∘ f) x))) :
    ∃ b : ℝ, ∀ᵐ x ∂μ, a x = b := by
  obtain ⟨_,u⟩ := H.horizontal.proj_lip
  exact constant_of_rows hd (coordinates H hf hi) (u.comp hf) ha t

end QINilpotent.PaperII.Leaf
