module

public import QINilpotent.PaperI.ThresholdContact.Power
public import QINilpotent.PaperI.ThresholdContact.Centre

/-! On the full algebra the first residual and the stable subspace vanish, in every choice of intrinsic first coordinates. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric


namespace Threshold
namespace Contact
open Cuts Mark Examples.Heis Scaling
open scoped RealInnerProductSpace ENNReal Pointwise

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Cocycle μ H e} {S : Action H (Hilbert μ)}
    {θ : V →ₗ[ℝ] Values V (Hilbert μ)} (h : F.Marked e S θ)

variable {U : Type*} [AddCommGroup U] [Module ℝ U]

theorem descends :
    let _ := ExpChart.lieRing C.smooth
    let _ := ExpChart.lieAlgebra C.smooth
    ∀ A : Piece ⊤ (Mark.second (⊤ : LieIdeal ℝ V)) U,
      ∀ f : Dual ℝ U, ∃ l : Dual ℝ Plane, f.comp A.p = l.comp O.p := by
  let _ := ExpChart.lieRing C.smooth
  let _ := ExpChart.lieAlgebra C.smooth
  intro _ _ A f
  let j := LinearMap.inl ℝ Plane ℝ
  refine ⟨(f.comp A.p).comp j,LinearMap.ext fun v => ?_⟩
  have hz : Z ∈ Mark.second (⊤ : LieIdeal ℝ V) := by
    rw [← XY]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)
  have he : v - j (O.p v) = v.2 • Z := by
    change v - (v.1,0) = v.2 • Z
    ext <;> simp [Z]
  have hA := A.kill _ ((Mark.second (⊤ : LieIdeal ℝ V)).toSubmodule.smul_mem v.2 hz)
  rw [← he,map_sub,sub_eq_zero] at hA
  exact congrArg f hA

include h

theorem stable_zero (gain : Strict F θ) :
    let _ := ExpChart.lieRing C.smooth
    let _ := ExpChart.lieAlgebra C.smooth
    ∀ (A : Piece ⊤ (Mark.second (⊤ : LieIdeal ℝ V)) U)
      (b : FirstMap e (avg θ) (⊤ : LieIdeal ℝ V)),
      residual S θ A C b ⊤ = ⊥ ∧ stable (residual S θ A C b) = ⊥ := by
  let _ := ExpChart.lieRing C.smooth
  let _ := ExpChart.lieAlgebra C.smooth
  intro _ _ A b
  have rem : residual S θ A C b ⊤ = ⊥ := by
    rw [residual_top]
    apply eq_bot_iff.mpr
    apply ModGain.le
    obtain ⟨K,hK,a,ha,lt,k⟩ := gain
    refine ⟨a,ha,lt,fun f _ => ?_⟩
    obtain ⟨l,hl⟩ := descends A f
    have eq : (eta A.p θ).flip f = ((initial e S e θ).original O).flip l := by
      exact LinearMap.ext fun X => congrArg (fluct (θ X)) hl
    change PowerOn (b.D C) (fun g p => size p (Scalar.integral e S ((eta A.p θ).flip f) g)) a
    rw [eq]
    exact bounded_power h hK k (b.D C) l
  refine ⟨rem,eq_bot_iff.mpr ((stable_le _ 1).trans ?_)⟩
  rw [chain_succ,chain_zero,rem]

end Contact

end Threshold

end QINilpotent.PaperI
