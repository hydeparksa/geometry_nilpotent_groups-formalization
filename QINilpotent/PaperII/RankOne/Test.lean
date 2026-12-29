module

public import QINilpotent.PaperII.RankOne.Ray
public import QINilpotent.PaperII.RankOne.Stable

/-! A non-zero Euler sum at positive coroot weight on a tested representation yields the growing coefficient. -/
@[expose] public section
namespace QINilpotent.PaperII.RankOne
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Koszul

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {a : V ≃ₗ[ℝ] V} {A B : L →L[ℝ] L} {n j k s : ℕ} {u v : L} {θ t : ℝ}
    {p : Fin s → L} {w : Fin s → ℝ} {N : Submodule ℝ L}
    {U W : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {σ : Action V W} {q : W →ₗ[ℝ] L} {ρ : Rep (fullGroup H.horizontal) W}
    {z : W}

namespace Data
variable (d : Data (fullGroup H.horizontal) Y α U)

theorem peak_test (t : Tested H ρ) (a : d.Peak ρ ν z) (p : 0 < ν (coroot α)) :
    positiveTest H (fullGroup H.horizontal) :=
  ray_test d.polar (.self _) t d.torus d.regular (d.ray a) (d.nonnegative a)
    ⟨coroot α,d.in_derived,p⟩

theorem peak_of_sum [FiniteDimensional ℝ U] (p : 0 < ν (coroot α))
    (nz : alternating (d.space ρ ν) ≠ 0) : ∃ z, d.Peak ρ ν z := by
  obtain ⟨f,hf,nf,k⟩ := (d.slice ρ p (stdOrthonormalBasis ℝ U)).test nz
  let r : Fin 0 → U := Fin.elim0
  refine ⟨f r,?_,?_,?_,k r⟩
  · intro a
    apply nf
    apply AlternatingMap.ext
    intro w
    rw [Subsingleton.elim w r]
    exact a
  · have t := hf.1 r
    rwa [zero_smul,add_zero] at t
  intro A h
  exact (hf.2 A h r).trans (congrArg f (Subsingleton.elim _ _))

theorem sum_test [FiniteDimensional ℝ U] (t : Tested H ρ) (p : 0 < ν (coroot α))
    (nz : alternating (d.space ρ ν) ≠ 0) :
    positiveTest H (fullGroup H.horizontal) := by
  obtain ⟨z,h⟩ := d.peak_of_sum p nz
  exact d.peak_test t h p

theorem homology_test [FiniteDimensional ℝ U] (h : Words e i c σ q)
    (p : 0 < ν (coroot α))
    (nz : alternating (d.space (representation d.polar h n j) ν) ≠ 0) :
    positiveTest H (fullGroup H.horizontal) :=
  d.sum_test (tested d.polar h n j) p nz

end Data

end QINilpotent.PaperII.RankOne
