module

public import QINilpotent.PaperI.CubicRelation.Samples

/-! The graded isomorphism of the two intrinsic groups detects triviality of a leading symbol. -/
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

include s

theorem inner_advance {j : ℕ} (test : Detects (restrict Q mK) j (q.comp N.subtype))
    {x : U} (h : x ∈ series (restrict P mJ) j)
    (van : RayReading μ 3 (fun t ω => q (F.b (a.exp (t • x.val)) ω)) 0) :
    x ∈ series (restrict P mJ) (j+1) := by
  obtain ⟨m,_,l,bij,_⟩ := s
  apply advance l bij.1 test h
  apply van.congr
  intro t
  exact (Cocycle.narrow_ae mK Q.smooth m ((mJ.restrict P.smooth).exp (t • x))).symm.mono
    fun _ e => congrArg q e

end QINilpotent.PaperI.Geometry
