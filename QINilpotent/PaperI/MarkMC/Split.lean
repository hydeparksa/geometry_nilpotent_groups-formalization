module

public import QINilpotent.PaperI.MarkMC.Equation

/-! Splitting off the mean in the pointwise bracket of the velocity. -/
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
variable (hS : Stationary S) (law : smoothLaw e)

omit [FiniteDimensional ℝ H] in
theorem const_real (v : H) : Realises (simple v (ones μ)) (fun _ => v) := by
  intro f
  rw [simple_apply]
  filter_upwards [Lp.coeFn_smul (f v) (ones μ), Lp.coeFn_const 2 μ (1:ℝ)] with ω a b
  rw [a,Pi.smul_apply,ones,b,Function.const_apply,smul_eq_mul,mul_one]

theorem fluct_real (p : Values H (Hilbert μ)) :
    Realises (fluct p) (fun ω => rep p ω - mean μ p) :=
  (rep_real p).sub (const_real _)

theorem split_real (p : Values H (Hilbert μ)) :
    ∀ᵐ ω ∂μ, rep p ω = mean μ p + rep (fluct p) ω := by
  filter_upwards [(rep_real _).unique (fluct_real p)] with ω h
  rw [h,add_sub_cancel]

noncomputable def lower (x y : H) (p q : Values H (Hilbert μ)) :=
  simple ⁅x,y⁆ (ones μ) + push (bracket H x) q - push (bracket H y) p

theorem lower_real (x y : H) (p q : Values H (Hilbert μ)) :
    Realises (lower x y p q) (fun ω => ⁅x,y⁆ + ⁅x,rep q ω⁆ - ⁅y,rep p ω⁆) :=
  ((const_real _).add ((rep_real q).push (bracket H x))).sub ((rep_real p).push (bracket H y))

theorem quadratic_real {x y r : Values H (Hilbert μ)}
    (hr : Realises r (fun ω => ⁅rep x ω,rep y ω⁆)) :
    Realises (r - lower (mean μ x) (mean μ y) (fluct x) (fluct y))
      (fun ω => ⁅rep (fluct x) ω,rep (fluct y) ω⁆) := by
  apply (hr.sub (lower_real _ _ _ _)).congr
  filter_upwards [split_real x,split_real y] with ω hx hy
  rw [hx,hy,add_lie,lie_add,lie_add,← lie_skew (rep (fluct x) ω) (mean μ y)]
  abel

include hS law in
omit [IsTopologicalGroup G] in
theorem fluct_pair (p : Values H (Hilbert μ)) (f : Dual ℝ H) (a : L) {u : Hilbert μ}
    (hu : S.Smooth e u) : ⟪fluct p f,S.D e a u⟫ = ⟪p f,S.D e a u⟫ := by
  rw [fluct_apply,LinearMap.sub_apply,inner_sub_left,simple_apply,real_inner_smul_left,
    hS.derivative (hu.hasD law a),mul_zero,sub_zero]

end QINilpotent.PaperI.Mark
