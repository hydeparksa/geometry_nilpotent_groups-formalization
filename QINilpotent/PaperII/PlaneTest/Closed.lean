module

public import QINilpotent.PaperII.PlaneTest.Descent

/-! A common good group element gives weak closedness for all tests through the smaller plane. -/
@[expose] public section
namespace QINilpotent.PaperII.PlaneTest
open Module Filter Topology Set Metric NNReal Forms MeasureTheory Leaf
open MeasureTheory.Measure (IsAddHaarMeasure)
open scoped RealInnerProductSpace InnerProduct ContDiff
open MatrixGroup Variation Adapted Orbit

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {J : Subgroup (V ≃ₗ[ℝ] V)} {R S B : Submodule ℝ V} {d : ℕ}
    {L : E →L[ℝ] V} {P A C : V →L[ℝ] V}
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    {F : U → V →L[ℝ] V}
variable {f : E → V} {k : ℝ≥0} {α β : Form V d}
    [MeasurableSpace (V →L[ℝ] V)] [BorelSpace (V →L[ℝ] V)]
    {K : Set (V →L[ℝ] V)}
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace V] [BorelSpace V]
    {μ : Measure E} [IsAddHaarMeasure μ]
namespace Chart
variable (h : Chart J R B P F)
include h

theorem single (lip : LipschitzWith k f) (a : A ∈ MatrixGroup.principal J)
    (s : ∀ᵐ z ∂μ, ∃ u, push A (plane f z) = push (F u) R)
    (m : MeasurableSet K) (ν : Form B (finrank ℝ B)) :
    weakClosed μ (fun z => (entry f ⁻¹' K).indicator (1 : E → ℝ) z •
      (ν.compContinuousLinearMap (B.orthogonalProjectionOnto.comp A)).compContinuousLinearMap
        (fderiv ℝ f z)) := by
  obtain ⟨H,j,t⟩ := h.descend a m
  let g := P.comp A ∘ f
  have b : ∀ᵐ z ∂μ, fderiv ℝ g z = P.comp (A.comp (fderiv ℝ f z)) := by
    filter_upwards [lip.ae_differentiableAt] with z d
    unfold g
    rw [fderiv_comp _ (P.comp A).differentiableAt d,ContinuousLinearMap.fderiv]
    rfl
  have q : ∀ᵐ z ∂μ, plane g z = push P (push A (plane f z)) := by
    filter_upwards [b] with z e
    rw [plane,e,range_push,range_push,plane]
  have r : ∀ᵐ z ∂μ, finrank ℝ (plane g z) ≤ finrank ℝ B := by
    filter_upwards [s,q] with z w e
    obtain ⟨u,n⟩ := w
    rw [e,n,h.rank]
  have w := mult_leaf_one ((P.comp A).lipschitzWith.comp lip) r (weight j _)
    (ν.compContinuousLinearMap B.orthogonalProjectionOnto)
  intro χ c p v
  refine Eq.trans (integral_congr_ae ?_) (w χ c p v)
  filter_upwards [q,s,b] with z e l u
  have z' : (entry f ⁻¹' K).indicator (1 : E → ℝ) z = flag H (plane g z) := by
    have d : z ∈ entry f ⁻¹' K ↔ (plane g z).starProjection ∈ H := by
      have p := congrArg (fun S : Submodule ℝ V => S.starProjection) e
      exact (t _ l).symm.trans (iff_of_eq (congrArg (· ∈ H) p.symm))
    unfold flag
    by_cases v : z ∈ entry f ⁻¹' K
    · rw [indicator_of_mem v,indicator_of_mem (d.mp v)]; rfl
    rw [indicator_of_notMem v,indicator_of_notMem (mt d.mpr v)]
  change _ = wedge _ (weighted g (flag H) _ z) v
  rw [weighted,Leaf.pull,z',u]
  have c' := h.retains
  congr 2
  change _ = flag H (plane g z) •
    (ν.compContinuousLinearMap ((B.orthogonalProjectionOnto.comp P).comp A)).compContinuousLinearMap
      (fderiv ℝ f z)
  rw [c']

end Chart

end QINilpotent.PaperII.PlaneTest
