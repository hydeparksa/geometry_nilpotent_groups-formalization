module

public import QINilpotent.PaperI.CubicRelation.Source

/-! The map into the intrinsic Lie algebra and its logarithmic rays. -/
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

variable {U : Submodule ℝ T} {N : Submodule ℝ M} {J : Subgroup A} {K : Subgroup R}
    (mJ : a.matches J U) (mK : d.matches K N)
    (Y : Split (restrict P mJ)) (X : Split (restrict Q mK))
    (s : Cocycle.InnerComparison mJ mK P Q Y X F θ)
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (q : M →ₗ[ℝ] Z)
variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G] [IsIsometricSMul G G]
    {D : Dilations G}
variable {L V : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {c : ℕ} (H : Stratified e D i c)
    [FiniteDimensional ℝ L]
    [FiniteDimensional ℝ V]
variable {u : G →* A} (hu : Continuous u) (into : ∀ g, u g ∈ J)

noncomputable def innerMap (e : ExpChart G L) := e.logHom (mJ.restrict P.smooth) (u.codRestrict J into)
  (hu.subtype_mk _)

omit [IsIsometricSMul G G] [IsTopologicalGroup G] [FiniteDimensional ℝ L] in
theorem innerMap_exp (y : L) (t : ℝ) :
    a.exp (t • (innerMap (e := e) P mJ hu into y).val) = u (e.exp (t • y)) := by
  have he := e.exp_logHom (mJ.restrict P.smooth) (u.codRestrict J into) (hu.subtype_mk _)
    (t • y)
  rw [map_smul] at he
  exact congrArg Subtype.val he

include H in
omit [IsIsometricSMul G G] [FiniteDimensional ℝ V] [FiniteDimensional ℝ L] in
theorem cubic_image {y : L} (hy : y ∈ stratum e i 2) :
    innerMap (e := e) P mJ hu into y ∈ series (restrict P mJ) 2 :=
  maps_to_term H (restrict P mJ) (u := u.codRestrict J into) (hu.subtype_mk _) 2 hy

include s in
omit [IsIsometricSMul G G] [FiniteDimensional ℝ L] [IsTopologicalGroup G] in
theorem advance_word {j : ℕ} (test : Detects (restrict Q mK) j (q.comp N.subtype))
    {y : L} (h : innerMap (e := e) P mJ hu into y ∈ series (restrict P mJ) j)
    (van : RayReading μ 3 (fun t ω => q (F.b (u (e.exp (t • y))) ω)) 0) :
    innerMap (e := e) P mJ hu into y ∈ series (restrict P mJ) (j+1) := by
  apply inner_advance Q P mJ mK Y X s q test h
  apply van.congr
  intro t
  rw [innerMap_exp P mJ hu into]

end QINilpotent.PaperI.Geometry
