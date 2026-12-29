module

public import QINilpotent.PaperI.ThresholdContact.Primitive
public import QINilpotent.PaperI.ThresholdPhysical.Error

/-! Distinct ordinary cut limits prohibit every nonzero scalar transfer, already in the original L² space. -/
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

def Different (S : Action H (Hilbert μ)) (θ : V →ₗ[ℝ] Values V (Hilbert μ)) :=
  ¬Agrees S ((initial e S e θ).original O) ((initial e S e θ).B O)

variable (bad : Different S θ)
include bad

theorem no_first {l : Dual ℝ Plane} {u : Hilbert μ}
    (primitive : ∀ a, S.HasD e a u (((initial e S e θ).original O) a l)) : l = 0 :=
  no_primitive ((initial e S e θ).B O) primitive bad

theorem no_transfer (h : F.Marked e S θ) {l : Dual ℝ Plane} {u : Hilbert μ}
    (primitive : ∀ g, (fun ω => l (error O e F θ g ω)) =ᵐ[μ] ⇑(S.T g u - u)) : l = 0 := by
  let α := (initial e S e θ).original O
  have he (g) : S.T g u = Scalar.integral e S (α.flip l) g + u :=
    sub_eq_iff_eq_add.mp (Lp.ext ((primitive g).symm.trans (error_eq C O h l g)))
  refine no_first bad (u := u) fun a => ?_
  unfold Action.HasD
  simp_rw [he]
  exact (Scalar.derivative (α := α.flip l) h.strong a).add_const _

theorem no_function (h : F.Marked e S θ) {l : Dual ℝ Plane} {u : Hilbert μ}
    (primitive : ∀ g, (fun ω => l (error O e F θ g ω)) =ᵐ[μ]
      fun ω => u (F.shift g ω) - u ω) : l = 0 := by
  apply no_transfer bad h (u := u)
  intro g
  exact (primitive g).trans (((h.acts g u).sub (ae_eq_refl _)).symm.trans
    (Lp.coeFn_sub _ _).symm)

end Contact

end Threshold

end QINilpotent.PaperI
