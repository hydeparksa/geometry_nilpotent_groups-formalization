module

public import QINilpotent.PaperII.PlaneRigidity.Leaves

/-! Plane stabilisation rules out a normalised counterexample by the finite-type criterion. -/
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

namespace Chart
variable (h : Chart (fullGroup H.horizontal) R W P F)
    (t : Graph.Flat e i R.subtypeL) (m : Submodule.span ℝ (axes (fullGroup H.horizontal) W R) = R)
    (n : finrank ℝ R = finrank ℝ W + 1)
include h t m n

theorem in_constraints (v : Normalised H.horizontal vol B) (s : Preserves H B R)
    (p : blockAt H.horizontal B x A) :
    A ∈ constraints (fullGroup H.horizontal) R Rᗮ := by
  intro K _ M a u y
  have q : A (M y.val) ∈ push M R :=
    h.stabilises t m n v s a p _ ⟨_,y.property,rfl⟩
  obtain ⟨w,e,r⟩ := q
  rw [← r]
  exact sub_eq_zero.mpr (u.lies Rᗮ ⟨w,e⟩)

theorem affine (vol : Measure G) [IsHaarMeasure vol]
    (j : Graph.Simple (fullGroup H.horizontal) ⊤)
    (p : R ≠ ⊤) (s : ∀ a ∈ fullGroup H.horizontal,
      push (operator a) R ∈ orbit (fullGroup H.horizontal) R) : globalAffinity D := by
  rw [H.global_iff]
  by_contra f
  obtain ⟨B,v⟩ := H.exists_normalised vol f
  have a : Rᗮ ≠ ⊥ := mt Submodule.orthogonal_eq_bot_iff.mp p
  have r : R ≠ ⊥ := fun b => by rw [b,Submodule.finrank_eq_zero.mpr rfl] at n; omega
  obtain ⟨z,k,q⟩ := Submodule.exists_mem_ne_zero_of_ne_bot r
  have b : (⟨z,k⟩ : R) ≠ 0 := fun h => q (congrArg Subtype.val h)
  have w := no_rank j (closed_full H) (show R ≤ Rᗮᗮ from (Submodule.orthogonal_orthogonal R).ge) a _ b
  exact LinearLaw.impossible v w fun _ _ _ l => h.in_constraints t m n v
    (fun _ g _ _ => s _ g) l

end Chart

end QINilpotent.PaperII.PlaneTest
