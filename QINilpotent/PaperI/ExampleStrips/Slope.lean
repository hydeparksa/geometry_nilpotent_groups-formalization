module

public import QINilpotent.PaperI.ExampleStrips.Read

/-! In physical coordinates the width factor in the displacement cancels the inverse width from differentiation. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Strips
open Module Set Filter Topology
open Heis Contact Paths MeasureTheory Cuts Mark Real
open Threshold.Strips (Law)
open scoped RealInnerProductSpace ENNReal NNReal

namespace Pattern
variable (P : Pattern)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Plane → E}

theorem derivative (k : ℕ) (h : Strip f) (ω : P.L.Ω) (v : V) :
    HasDerivAt (fun t : ℝ => R k • P.read k f (P.L.shift (e.exp (t • v)) ω))
      (P.read k (fun p => fderiv ℝ f p v.1) ω) 0 := by
  let r := R k
  let z := P.phase ω
  let F (t : ℝ) := if P.L.k ω = k then f (z+(t*r⁻¹) • v.1) else 0
  have he : (fun t : ℝ => R k • P.read k f (P.L.shift (e.exp (t • v)) ω))
      =ᶠ[𝓝 0] fun t => R k • F t := by
    have hc : Continuous (fun t : ℝ => |(e.exp (t • v)).y|) := by fun_prop
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds (by simp [e.zero]
      : |(e.exp ((0:ℝ) • v)).y| < 1/8))] with t ht
    rw [P.near ht k h]
    have eq : r⁻¹ • ((e.exp (t • v)).x,(e.exp (t • v)).y) = (t*r⁻¹) • v.1 :=
      by change r⁻¹ • (t • v.1) = _; rw [smul_smul,mul_comm]
    unfold F
    simp only [eq,z,r]
  rw [read]
  apply HasDerivAt.congr_of_eventuallyEq _ he
  unfold F
  by_cases hk : P.L.k ω = k
  · have hh := ((hasDerivAt_id' (0:ℝ)).mul_const r⁻¹).smul_const v.1 |>.const_add z
    have hd := ((h.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 hh).const_smul r
    simp only [zero_mul,zero_smul,add_zero,one_mul,map_smul,smul_smul,
      mul_inv_cancel₀ (pos k).ne',one_smul,r,Function.comp_def] at hd
    simp only [ite_eq_left hk]
    exact hd
  simp only [ite_eq_right hk,smul_zero]
  exact hasDerivAt_const _ _

theorem cost (k : ℕ) {f : Plane → Plane} (h : Strip f) :
    PlaneField (fun ω => R k • P.read k f ω) := by
  obtain ⟨C,hC⟩ := P.read_bound k h
  refine ⟨(P.read_meas k h.smooth.continuous).const_smul (R k),‖R k‖*C,fun ω => ?_⟩
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hC ω) (norm_nonneg _)

theorem direction (v : Plane) (h : Strip f) : Strip (fun p => fderiv ℝ f p v) :=
  ⟨h.diff.smooth.clm_apply contDiff_const,fun x y => by rw [h.diff.period x y],
    fun p hp => by rw [h.diff.flat p hp]; rfl⟩

theorem rate (k : ℕ) {f : Plane → Plane} (h : Strip f) (v : V) :
    PlaneField (P.read k (fun p => fderiv ℝ f p v.1)) :=
  ⟨P.read_meas k (direction _ h).smooth.continuous,P.read_bound k (direction _ h)⟩

end Pattern

end QINilpotent.PaperI.Examples.Strips
