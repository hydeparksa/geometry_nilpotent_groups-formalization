module

public import QINilpotent.PaperII.ShortCells.Transport

/-! The alternating rank of a chain space splits into the two adjacent exact spaces unless the test has already succeeded on homology. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Koszul Cut LastLowering RankOne
open RankOne.Data (label)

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
    {C : Chain L n}
    {f : Alt U (Chain L n) k} {g : Alt U (Chain L (n+1)) k}

namespace Parameters
variable (d : Parameters (fullGroup H.horizontal) Y α U)
variable [FiniteDimensional ℝ U]
variable (l : Generated (fullGroup H.horizontal) Y μ) (h : Words e i c σ q)
include l

include h in
theorem dimension (n k j : ℕ) (t : ℝ) :
    finrank ℝ (d.cells j t (n+1) k) =
    finrank ℝ (d.exactMaps j t n k) +
      (finrank ℝ (d.space (representation d.polar h n j) (label μ α j t) k) +
      finrank ℝ (d.exactMaps j t (n+1) k)) := by
  obtain ⟨b⟩ := bridge d.polar h n j
  have a := Euler.rank_restriction (d.closedMaps j t n k)
    (LinearMap.compAlternatingMapₗ ℝ b.proj)
  rw [d.image l h b,d.exact_ker b.proj b.exact] at a
  rw [a]
  exact (Euler.rank_restriction (d.cells j t (n+1) k) (RankOne.Data.edge H U n k)).symm

theorem cancellation (n j : ℕ) (t : ℝ)
    (p : 0 < t) (bad : ¬ positiveTest H (fullGroup H.horizontal)) :
    alternating (d.cells j t (n+1)) =
      alternating (d.exactMaps j t n) + alternating (d.exactMaps j t (n+1)) := by
  obtain ⟨W,ng,ip,fd,σ,q,h⟩ := words_exist e i c
  have e : alternating (d.space (representation d.polar h n j) (label μ α j t)) = 0 := by
    by_contra v
    apply bad (d.homology_test h _ v)
    have a := d.label_value μ j 0 t
    rw [zero_smul,add_zero,Nat.cast_zero,mul_zero,add_zero] at a
    rwa [a]
  conv_rhs => rhs; rw [← zero_add (alternating _),← e]
  unfold alternating
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [d.dimension l h]
  push_cast
  ring


end Parameters

end QINilpotent.PaperII.Short
