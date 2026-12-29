module

public import QINilpotent.PaperII.PlaneRigidity.Common

/-! A plane which is constant on almost every leaf is independent of the leaf. -/
@[expose] public section
namespace QINilpotent.PaperII.PlaneTest
open Module Filter Topology Set Metric NNReal Forms MeasureTheory Leaf
open MeasureTheory.Measure (IsAddHaarMeasure)
open scoped RealInnerProductSpace InnerProduct ContDiff
open MatrixGroup Variation Adapted Orbit
open GenericFrame OrbitForms WeakMinor GraphLimit
open MeasureTheory.Measure (IsHaarMeasure)

variable {G E : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {D : Dilations G}
    {k l : ℝ≥0} {x y : G}
    {L V : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {c : ℕ}
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ν : Measure E} [IsAddHaarMeasure ν]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [IsIsometricSMul G G]
    [FiniteDimensional ℝ L] {H : Stratified e D i c} {B : G ≃ G} {T : E →L[ℝ] V}
    [MeasurableSpace G] [BorelSpace G] {vol : Measure G} [IsHaarMeasure vol]
    [SecondCountableTopology G] {A : V →ₗ[ℝ] V}
    {R S W : Submodule ℝ V} {a : V ≃ₗ[ℝ] V}
    {K P : V →L[ℝ] V}
    {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    {F : U → V →L[ℝ] V}

omit [SecondCountableTopology G] [BorelSpace G] in
theorem common_plane (hf : LipschitzWith k B) (hi : LipschitzWith l B.symm)
    (t : Graph.Flat e i T) (inj : Function.Injective T)
    (p : ∀ᵐ x ∂vol, ∃ S : Submodule ℝ V, finrank ℝ S = finrank ℝ E ∧
      ∀ᵐ z ∂ν, plane (Horizon.first H B T x) z = S) :
    ∃ S : Submodule ℝ V, finrank ℝ S = finrank ℝ E ∧
      ∀ᵐ x ∂vol, ∀ᵐ z ∂ν, plane (Horizon.first H B T x) z = S := by
  obtain ⟨g,f⟩ := Horizon.conclusion H ν hf hi t inj
  obtain ⟨x,S,m,h⟩ := p.exists
  have b := transfer_plane (f.transfer x 1) h
  refine ⟨S,m,?_⟩
  filter_upwards [p] with y q
  obtain ⟨R,n,a⟩ := q
  rwa [limit_plane f.rank b (transfer_plane (f.transfer y 1) a) m n]

omit [SecondCountableTopology G] [BorelSpace G] in
theorem block_plane (hf : LipschitzWith k B) (t : Graph.Flat e i T)
    (h : ∀ᵐ x ∂vol, ∀ᵐ z ∂ν, plane (Horizon.first H B T x) z = S)
    (m : blockAt H.horizontal B x A) :
    (A.comp T.toLinearMap).range ≤ S := by
  apply (lies_iff (L := A.toContinuousLinearMap.comp T)).mpr
  apply lies_of_test
  intro ξ v
  have q : Dense {y | test (0 : S →L[ℝ] Sᗮ) 1 ξ ∈
      WeakMinor.null ν (Horizon.first H B T y) 1} :=
    Measure.dense_of_ae (h.mono fun _ e => test_zero (e.mono fun _ z => lies_iff.mp z.le) ξ)
  exact Horizon.at_block hf t m q v

end QINilpotent.PaperII.PlaneTest
