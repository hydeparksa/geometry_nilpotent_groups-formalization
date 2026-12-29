module

public import QINilpotent.PaperI.ListBand.Additional
public import Mathlib.Topology.ContinuousMap.CompactlySupported

/-! Compactly supported continuous kernels on an orthogonal action. This
includes the smooth kernels and the Lipschitz kernels in the common majorant. -/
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

noncomputable def massAbs (ν : Measure G) (f : C_c(G, ℝ)) := ∫ g, |f g| ∂ν

omit [Group G] [BorelSpace G] [IsFiniteMeasureOnCompacts ν] in
theorem massAbs_nonneg (ν : Measure G) (f : C_c(G, ℝ)) : 0 ≤ massAbs ν f :=
  integral_nonneg fun _ => abs_nonneg _

omit [Group G] in
theorem weight_int (ν : Measure G) [IsFiniteMeasureOnCompacts ν] (f : C_c(G, ℝ)) :
    Integrable f ν := f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport'

variable (ν) (hS : S.Strong)

include hS in
theorem weighted_int (f : C_c(G, ℝ)) (x : Hilbert μ) :
    Integrable (fun g => f g • S.T g x) ν :=
  (f.continuous.smul (hS x)).integrable_of_hasCompactSupport f.hasCompactSupport'.smul_right

omit [BorelSpace G] [IsFiniteMeasureOnCompacts ν] in
theorem weighted_norm (S : Action G (Hilbert μ)) (f : C_c(G, ℝ)) (x : Hilbert μ) :
    ‖∫ g, f g • S.T g x ∂ν‖ ≤ massAbs ν f * ‖x‖ := by
  apply (norm_integral_le_integral_norm _).trans_eq
  simp only [norm_smul,S.norm,Real.norm_eq_abs,massAbs,integral_mul_const]

noncomputable def convolve : C_c(G, ℝ) →ₗ[ℝ] Hilbert μ →L[ℝ] Hilbert μ where
  toFun f := LinearMap.mkContinuous
    { toFun := fun x => ∫ g, f g • S.T g x ∂ν
      map_add' := fun x y => by
        simp only [map_add,smul_add,integral_add (weighted_int ν hS f x) (weighted_int ν hS f y)]
      map_smul' := fun t x => by
        simp only [map_smul,smul_comm _ t,integral_smul,RingHom.id_apply] }
    (massAbs ν f) (weighted_norm ν S f)
  map_add' f k := by
    refine ContinuousLinearMap.ext fun x => ?_
    exact (integral_congr_ae (ae_of_all _ fun g => add_smul (f g) (k g) (S.T g x))).trans
      (integral_add (weighted_int ν hS f x) (weighted_int ν hS k x))
  map_smul' c f := by
    refine ContinuousLinearMap.ext fun x => ?_
    exact (integral_congr_ae (ae_of_all _ fun g => mul_smul c (f g) (S.T g x))).trans
      (integral_smul c _)

theorem convolve_apply (f : C_c(G, ℝ)) (x : Hilbert μ) :
    convolve ν hS f x = ∫ g, f g • S.T g x ∂ν := rfl

theorem convolve_norm (f : C_c(G, ℝ)) (x : Hilbert μ) :
    ‖convolve ν hS f x‖ ≤ massAbs ν f * ‖x‖ := weighted_norm ν S _ _

theorem convolve_inner (f : C_c(G, ℝ)) (x y : Hilbert μ) :
    ⟪y,convolve ν hS f x⟫ = ∫ g, f g * ⟪y,S.T g x⟫ ∂ν := by
  rw [convolve_apply,← integral_inner (weighted_int ν hS f x)]
  simp only [real_inner_smul_right]

end QINilpotent.PaperI.Transfer
