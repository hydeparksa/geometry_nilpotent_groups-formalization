module

public import QINilpotent.PaperI.CubicRelation.Image

/-! Paper I §7, the two lower central inclusions in le:cubicrel. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise

universe u
variable {Ω T : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A R M : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Group R] [TopologicalSpace R] [IsTopologicalGroup R]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
    {d : ExpChart R M} {m : ℕ} (Q : CentralFiltration d m)
    {a : ExpChart A T} {n : ℕ} (P : CentralFiltration a n)
    {F : Cocycle μ A d}
    {θ : T →ₗ[ℝ] Values M (Hilbert μ)}

variable {U : Submodule ℝ T} {J : Subgroup A} {K : Subgroup R}
    (mJ : a.matches J U)
    (Y : Split (restrict P mJ))
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G] [IsIsometricSMul G G]
    {D : Dilations G}
variable {L V : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {c : ℕ} (H : Stratified e D i c)
    [FiniteDimensional ℝ L]
    [FiniteDimensional ℝ V]
variable {u : G →* A} (hu : Continuous u) (into : ∀ g, u g ∈ J)

omit [IsIsometricSMul G G] [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]

include H in
theorem cubic_third {y : L} (hy : y ∈ stratum e i 2) :
    let _ := ExpChart.lieRing Q.smooth
    let _ := ExpChart.lieAlgebra Q.smooth
    ∀ (I : LieIdeal ℝ M) (mK : d.matches K I.toSubmodule) (X : Split (restrict Q mK)),
      Cocycle.InnerComparison mJ mK P Q Y X F θ →
    ∀ p : Piece (third I) (fourth I) Z,
      RayReading μ 3 (fun t ω => p.p (F.b (u (e.exp (t • y))) ω)) 0 →
      innerMap (e := e) P mJ hu into y ∈ series (restrict P mJ) 3 := by
  let _ := ExpChart.lieRing Q.smooth
  let _ := ExpChart.lieAlgebra Q.smooth
  intro _ _ I mK X s p van
  obtain ⟨_,_,a₂,a₃,_⟩ := matched_layers Q I mK
  exact advance_word Q P mJ mK Y X s p.p hu into (detects_piece Q 2 I _ _ mK a₂ a₃ p)
    (cubic_image P mJ H hu into hy) van

omit [IsTopologicalGroup G] in
theorem cubic_fourth {y : L}
    (h : innerMap (e := e) P mJ hu into y ∈ series (restrict P mJ) 3) :
    let _ := ExpChart.lieRing Q.smooth
    let _ := ExpChart.lieAlgebra Q.smooth
    ∀ (I : LieIdeal ℝ M) (mK : d.matches K I.toSubmodule) (X : Split (restrict Q mK)),
      Cocycle.InnerComparison mJ mK P Q Y X F θ →
    ∀ p : Piece (fourth I) (fifth I) Z,
      RayReading μ 3 (fun t ω => p.p (F.b (u (e.exp (t • y))) ω)) 0 →
      innerMap (e := e) P mJ hu into y ∈ series (restrict P mJ) 4 := by
  let _ := ExpChart.lieRing Q.smooth
  let _ := ExpChart.lieAlgebra Q.smooth
  intro _ _ I mK X s p van
  obtain ⟨_,_,_,a₃,a₄⟩ := matched_layers Q I mK
  exact advance_word Q P mJ mK Y X s p.p hu into (detects_piece Q 3 I _ _ mK a₃ a₄ p)
    h van

end QINilpotent.PaperI.Geometry
