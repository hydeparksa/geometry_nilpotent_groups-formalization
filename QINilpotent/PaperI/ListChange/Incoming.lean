module

public import QINilpotent.PaperI.ListChange.Match

/-! The first derivative removes the incoming increment. Further
derivatives can then be transferred without an error term. -/
@[expose] public section
namespace QINilpotent.PaperI.Transfer
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Measure PaperII
open scoped CompactlySupported

open Estimates

variable {G H L M : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [Group H] [MetricSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup M] [NormedSpace ℝ M]
    {e : ExpChart G L} {d : ExpChart H M} {p : H →* G} (hp : Continuous p)
    (law : smoothLaw e) (law' : smoothLaw d)
    {φ : Kernel d} {ψ : Kernel e} {K : Set L} {y : G}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace H] [BorelSpace H]
    {ν : Measure G} {η : Measure H} [IsHaarMeasure ν] [IsHaarMeasure η]
    {u : H → Hilbert μ} {f : G → Hilbert μ}
    [FiniteDimensional ℝ L] [FiniteDimensional ℝ M]
variable (A : G → Hilbert μ →L[ℝ] Hilbert μ)
    (hu : Continuous u) (hf : Continuous f)
    (add : ∀ y h, f (y*p h) = f y + A y (u h))

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ M]
    [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] [MetricSpace G] in
include add in
theorem incoming_zero (η : Measure H) [IsHaarMeasure η] [IsMulRightInvariant η]
    (x : M) (y : G) (φ : Kernel d) :
    (∫ h, (testField law' univ x φ).val h • f (y*p h) ∂η) =
      A y (pair η u hu (testField law' univ x φ)) := by
  let ψ := testField law' univ x φ
  have i : Integrable (fun h => ψ.val h • f y) η := (weight_int η (weight ψ)).smul_const _
  have j := (A y).integrable_comp (pair_int η u hu ψ)
  change (∫ h, ψ.val h • f (y*p h) ∂η) = A y (pair η u hu ψ)
  rw [pair_apply,← (A y).integral_comp_comm (pair_int η u hu ψ)]
  have eq (h : H) : ψ.val h • f (y*p h) =
      ψ.val h • f y + A y (ψ.val h • u h) := by rw [add,smul_add,map_smul]
  simp_rw [eq]
  rw [integral_add i j,integral_smul_const,show (∫ h, ψ.val h ∂η) = 0 from
    field_mass law' η _ φ,zero_smul,zero_add]

include add in
theorem incoming_match (ν : Measure G) [IsHaarMeasure ν] [IsMulRightInvariant ν]
    (η : Measure H) [IsHaarMeasure η] [IsMulRightInvariant η] (x : M) :
    Matches hp law η ν
      (fun y => (A y).toLinearMap.comp ((pair η u hu).comp (-(testField law' univ x))))
      ((pair ν f hf).comp (-(testField law univ (d.logHom e p hp x)))) := by
  let a := fun y => pair (e := d) η (fun h => f (y*p h))
    (hf.comp (continuous_const.mul hp))
  have b : Matches hp law η ν a (pair ν f hf) :=
    fun φ ψ => spread_pair hp ν η hf φ ψ
  have eq : (fun y => (A y).toLinearMap.comp
      ((pair η u hu).comp (-(testField law' univ x)))) =
      (fun y => (a y).comp (-(testField law' univ x))) := by
    funext y
    refine LinearMap.ext fun φ => ?_
    simp only [LinearMap.comp_apply,LinearMap.neg_apply,map_neg,
      ContinuousLinearMap.coe_coe]
    exact congrArg Neg.neg (incoming_zero law' A hu add η x y φ).symm
  rw [eq]
  exact b.derivative law' x

end QINilpotent.PaperI.Transfer
