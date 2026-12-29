module

public import QINilpotent.PaperII.RowCriterion.Assemble

/-! The projected differential is invertible as soon as the
horizontal block is. Surjectivity on horizontal exponentials suffices
by generation. -/
@[expose] public section
namespace QINilpotent.PaperII.RowCriterion
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible ChartPolynomial Fibres Moments Separation

variable {E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [AddCommGroup W] [Module ℝ W]
    {J : Subgroup (E ≃ₗ[ℝ] E)} {T : Submodule ℝ (E →L[ℝ] E)}
    {d : Loss.System J T W} {a b : d.indices}
    {G L : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {i : d.row 0 →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [MeasurableSpace G] {μ : Measure G}
    {F : G → G} {g : G → E} {u : G → d.Parameters} {s : Set G}
    {S : Finset d.indices}
    [BorelSpace G] [IsHaarMeasure μ] [SecondCountableTopology G]
    [LocallyCompactSpace G] [IsIsometricSMul G G]

omit [MeasurableSpace G] [BorelSpace G] [IsHaarMeasure μ] [SecondCountableTopology G] in
theorem regular (H : Stratified e D i c) (l : LocallyLipschitz F)
    {x : G} (h : pansuAt D F x) (q : Function.Surjective (H.pansuBlock F x)) :
    signed e D F x ≠ 0 := by
  obtain ⟨A,m,b⟩ := h
  have t : A.range = ⊤ := by
    apply H.generate_of_contains
    intro w
    obtain ⟨v,rfl⟩ := q w
    refine ⟨e.exp (i v),?_⟩
    rw [H.block_incl l,m.pansu_eq b,e.exp_logHom]
  have z : Function.Surjective (pansu e D F x).toLinearMap := by
    intro y
    have r : e.exp y ∈ A.range := by rw [t]; exact Subgroup.mem_top _
    obtain ⟨n,d⟩ := r
    refine ⟨e.exp.symm n,?_⟩
    rw [ContinuousLinearMap.coe_coe,m.pansu_eq b,e.logHom_apply,e.exp.apply_symm_apply,d,
      e.exp.symm_apply_apply]
  change (pansu e D F x).toLinearMap.det ≠ 0
  rw [Ne,LinearMap.det_eq_zero_iff_ker_ne_bot,not_not,LinearMap.ker_eq_bot,
    LinearMap.injective_iff_surjective]
  exact z

theorem block (H : Stratified e D i c) (μ : Measure G) [IsHaarMeasure μ]
    (l : LocallyLipschitz F) (p : LocallyLipschitz g)
    (t : ∀ x, proj d 0 (g x) = H.horizontal.p (F x)) :
    ∀ᵐ x ∂μ, (proj d 0).comp (diff e i g x) = H.pansuBlock F x := by
  have r : (d.row 0).orthogonalProjectionOnto ∘ g = H.horizontal.p ∘ F := funext t
  filter_upwards [Admissible.chain H μ p (d.row 0).orthogonalProjectionOnto.differentiable,
    H.ae_pansu μ l] with x a m
  rw [r,ContinuousLinearMap.fderiv] at a
  exact a.symm.trans (diff_at (H.block_deriv m))

end QINilpotent.PaperII.RowCriterion
