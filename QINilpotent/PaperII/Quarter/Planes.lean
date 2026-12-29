module

public import QINilpotent.PaperII.Quarter.Sign

/-! Select one nonzero vector on the highest plane.
Its orbit spans. Each transported pair defines an injective
real parametrisation by the complex numbers. -/
@[expose] public section
namespace QINilpotent.PaperII.Quarter
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible ChartPolynomial Flow
open QINilpotent.PaperII.Planes Variation MatrixGroup Orbit RowCriterion Retract Adapted Roots
open QINilpotent.PaperII.Span Parabolic Reduction
open scoped RealInnerProductSpace InnerProduct
open EntirePlane

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}
    {J K : V →L[ℝ] V}

omit [FiniteDimensional ℝ V] in
theorem independent (j : ∀ v, J (J v) = -v) (n : x ≠ 0) : LinearIndependent ℝ ![x,J x] := by
  have b : J x ≠ 0 := by
    intro w
    have d := j x
    rw [w,map_zero] at d
    exact n (neg_eq_zero.mp d.symm)
  refine linearIndependent_fin2.mpr ⟨b,fun r h => ?_⟩
  change r • J x = x at h
  have t := congrArg J h
  rw [map_smul,j,smul_neg] at t
  rw [← t,smul_neg,smul_smul,← neg_smul] at h
  have a : -(r*r) = (1:ℝ) := smul_left_injective ℝ n (h.trans (one_smul ℝ x).symm)
  nlinarith [sq_nonneg r]

omit [FiniteDimensional ℝ V] in
theorem injective (b : LinearIndependent ℝ ![x,y]) :
    Function.Injective (HighestSpace.plane x y) := by
  apply (LinearMap.ker_eq_bot (f := (HighestSpace.plane x y).toLinearMap)).mp
  apply LinearMap.ker_eq_bot'.mpr
  intro z h
  have t := Fintype.linearIndependent_iff.mp b ![z.re,z.im] (by
    rw [Fin.sum_univ_two]
    exact h)
  exact Complex.ext (t 0) (t 1)

theorem spanning (b : Graph.Simple G ⊤) (n : x ≠ 0) :
    Submodule.span ℝ {y | ∃ a ∈ G, a x = y} = ⊤ := by
  refine top_unique ((b.generates x Submodule.mem_top n).trans (cyclic_le ?_))
  intro A h y m
  obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp m
  obtain ⟨a,t,rfl⟩ := principal_sub G h
  rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a,t,rfl⟩)

end QINilpotent.PaperII.Quarter
