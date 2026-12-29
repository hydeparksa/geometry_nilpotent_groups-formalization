module

public import QINilpotent.PaperI.LiftCut.Primitive

/-! The lifted primitive, its covariant derivative and the quadratic correction lie in the stated ideals. -/
@[expose] public section
namespace QINilpotent.PaperI.Mark
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace

universe u
variable {Ω L : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {H : Type*} [LieRing H] [LieAlgebra ℝ H] [FiniteDimensional ℝ H]
    {ψ : L →ₗ[ℝ] Values H (Hilbert μ)}
variable {U : Type*} [AddCommGroup U] [Module ℝ U] {N : LieIdeal ℝ H}
variable (V : Piece N (second N) U) {M : Space S} {p : Values U (Hilbert μ)}
    {A : L →ₗ[ℝ] H} {v : L →ₗ[ℝ] Values H (Hilbert μ)}
    [FiniteDimensional ℝ U]

omit [IsProbabilityMeasure μ] [TopologicalSpace G] [IsTopologicalGroup G]

theorem lift_within (x : L) : Within N (cov A (push V.s p) (raw V A M p v) x) := by
  rw [cov_apply,raw_apply]
  apply (within_map V.mem _).add
  exact within_map (f := (bracket H (A x)).comp V.s) (fun u => N.lie_mem (V.mem u)) p

theorem lift_error (hv : ∀ a, Within N (v a)) (x : L) :
    Within (second N) (cut M (v x) - cov A (push V.s p) (raw V A M p v) x) := by
  apply Within.lower V (((hv x).cut_mem M).sub (lift_within V x))
  rw [map_sub,lift_first,cut_push,sub_self]

theorem lift_second (hv : ∀ a, Within N (v a)) (x : L) :
    corr A (push V.s p) (raw V A M p v) v x ∈ second N := by
  rw [corr_apply]
  have hp := within_map V.mem p
  exact (second N).sub_mem (hp.pair_mem (hv x)) ((second N).smul_mem _
    (hp.pair_mem (lift_within V x)))

theorem lift_projection {W : Type*} [AddCommGroup W] [Module ℝ W]
    (T : Piece (second N) (third N) W) (hp : cut M p = p) (hv : ∀ a, Within N (v a)) (x : L) :
    T.p (corr A (push V.s p) (raw V A M p v) v x) =
      (1/2 : ℝ) • pair (beta V T) p (cut M (push V.p (v x))) := by
  have ha := within_map V.mem p
  rw [corr_apply,map_sub,map_smul,ha.pair_beta V T (hv x),ha.pair_beta V T (lift_within V x),
    lift_section,lift_first,cut_remove _ hp]
  match_scalars
  ring

end QINilpotent.PaperI.Mark
