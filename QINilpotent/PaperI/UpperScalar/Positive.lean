module

public import QINilpotent.PaperI.TransportMarked.Theorem
public import QINilpotent.PaperI.OrderedPhysical.Scalar
public import QINilpotent.PaperI.KernelList.Inputs
public import QINilpotent.PaperI.OrderedHidden.Theorem

/-! The definite direction may be taken from any scalar normal form once the first kernel agrees with the radical. -/
@[expose] public section
namespace QINilpotent.PaperI.Upper
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Ordered
open scoped RealInnerProductSpace
open Traces Transport

variable {ι : Type*} {U : Type*} [AddCommGroup U] [Module ℝ U]
    {T : Triple U ℝ} {τ : U →ₗ[ℝ] Dual ℝ U} [Fintype ι] [DecidableEq ι] {A : Diagonal T ι}

theorem diagonal_positive (A : Diagonal T ι) (h : radical T = T.first) :
    Definite T A.d := by
  refine ⟨A.passive,fun x hx => ?_⟩
  rw [h,A.first] at hx
  push Not at hx
  obtain ⟨j,hj⟩ := hx
  rw [A.definite]
  exact Finset.sum_pos' (fun i _ => mul_self_nonneg _) ⟨j,Finset.mem_univ _,mul_self_pos.mpr hj⟩

end QINilpotent.PaperI.Upper
