module

public import QINilpotent.PaperI.ListKernel.Support

/-! Adjoints and changes of base point for a convolution. -/
@[expose] public section
namespace QINilpotent.PaperI.Transfer
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Measure
open scoped CompactlySupported

variable {Ω G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    {ν : Measure G} [IsFiniteMeasureOnCompacts ν]
    {S : Action G (Hilbert μ)} {x y : Hilbert μ} {f k : C_c(G, ℝ)}

variable [IsTopologicalGroup G]

noncomputable def reflect (f : C_c(G, ℝ)) : C_c(G, ℝ) :=
  ⟨⟨fun g => f g⁻¹,f.continuous.comp continuous_inv⟩,
    f.hasCompactSupport'.comp_homeomorph (Homeomorph.inv G)⟩

noncomputable def slide (z : G) (f : C_c(G, ℝ)) : C_c(G, ℝ) :=
  ⟨⟨fun g => f (z*g),f.continuous.comp (continuous_const.mul continuous_id)⟩,
    f.hasCompactSupport'.comp_homeomorph (Homeomorph.mulLeft z)⟩

omit [MeasurableSpace G] [BorelSpace G] in
theorem reflect_val (f : C_c(G, ℝ)) (z : G) : reflect f z = f z⁻¹ := rfl

omit [MeasurableSpace G] [BorelSpace G] in
theorem reflect_twice (f : C_c(G, ℝ)) : reflect (reflect f) = f := by
  ext g
  rw [reflect_val,reflect_val,inv_inv]

omit [MeasurableSpace G] [BorelSpace G] in
theorem slide_val (f : C_c(G, ℝ)) (z g : G) : slide z f g = f (z*g) := rfl

variable (ν) (hS : S.Strong)

omit [IsFiniteMeasureOnCompacts ν] in
theorem mass_reflect [IsInvInvariant ν] (f : C_c(G, ℝ)) :
    (∫ g, reflect f g ∂ν) = ∫ g, f g ∂ν := integral_inv_eq_self _ _

omit [IsFiniteMeasureOnCompacts ν] in
theorem abs_reflect [IsInvInvariant ν] (f : C_c(G, ℝ)) :
    massAbs ν (reflect f) = massAbs ν f := integral_inv_eq_self (fun g => |f g|) _

theorem convolve_adjoint [IsInvInvariant ν] (f : C_c(G, ℝ)) (x y : Hilbert μ) :
    ⟪convolve ν hS f x,y⟫ = ⟪x,convolve ν hS (reflect f) y⟫ := by
  rw [real_inner_comm,convolve_inner,convolve_inner,
    ← integral_inv_eq_self (fun g => reflect f g * ⟪x,S.T g y⟫) ν]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  simp only [reflect_val,inv_inv,S.adj g]
  rw [real_inner_comm]

theorem convolve_slide [IsMulLeftInvariant ν] (z : G) (f : C_c(G, ℝ)) (x : Hilbert μ) :
    S.T z⁻¹ (convolve ν hS f x) = convolve ν hS (slide z f) x := by
  rw [convolve_apply,convolve_apply,← (S.T _).integral_comp_comm (weighted_int ν hS f x),
    ← integral_mul_left_eq_self (fun g => S.T z⁻¹ (f g • S.T g x)) z]
  exact integral_congr_ae (Eventually.of_forall fun g => by
    simp only [slide_val,map_smul,S.mul,S.inv_apply])

theorem convolve_left [IsMulRightInvariant ν] (z : G) (f : C_c(G, ℝ)) (x : Hilbert μ) :
    convolve ν hS f (S.T z x) = ∫ g, f (g*z⁻¹) • S.T g x ∂ν := by
  rw [convolve_apply,← integral_mul_right_eq_self (fun g => f (g*z⁻¹) • S.T g x) z]
  simp only [mul_inv_cancel_right,S.mul]

end QINilpotent.PaperI.Transfer
