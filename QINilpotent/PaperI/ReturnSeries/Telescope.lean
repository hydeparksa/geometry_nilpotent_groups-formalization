module

public import QINilpotent.PaperI.ReturnSeries.Crossing

/-! An adjoint average at scale n−m is the initial average plus the first m neighbouring differences. -/
@[expose] public section
namespace QINilpotent.PaperI.Returns
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Measure Estimates Transfer
open PaperII (Dilations Stratified OrthogonalAction)
open PaperII.OrthogonalAction (diff)
open Areas (Bound BoxCost sample sample_cont paired shifted shifted_cont atHeight atHeight_apply)
open scoped CompactlySupported

variable {G L V ι : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {σ : DyadicLaw G} {w : ι → L} {a : ι → ℝ}
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ} {H : Stratified e δ i c}
    {φ ψ : Kernel e} {m : ℕ}
variable [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
    [IsHaarMeasure ν]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Action G (Hilbert μ)} {x y : Hilbert μ} {f : G → Hilbert μ}
    {s : ℝ} {α : ι → Hilbert μ}

variable (ν : Measure G) [IsHaarMeasure ν] (σ : DyadicLaw G) (hS : S.Strong)

noncomputable def dualTest (e : ExpChart G L) (i : ℤ) (x : Hilbert μ) :
    Kernel e →ₗ[ℝ] Hilbert μ :=
  (Transfer.pair ν _ ((hS x).comp (σ.cont i))).comp OrthogonalAction.reflect

theorem dualTest_val (i : ℤ) (x : Hilbert μ) (φ : Kernel e) :
    dualTest ν σ hS e i x φ = dual ν σ hS φ i x := rfl

theorem dual_sum [Fintype ι] (k : ι → Kernel e) (j : ℤ) (x : Hilbert μ) :
    dual ν σ hS (∑ i, k i) j x = ∑ i, dual ν σ hS (k i) j x := by
  simp only [← dualTest_val,_root_.map_sum]

variable [MeasurableSpace L] [BorelSpace L] [FiniteDimensional ℝ L]
    (hν : IsAddHaarMeasure (ν.map e.exp.symm))
include hν

theorem dual_resize (φ : Kernel e) (i d : ℤ) :
    dual ν σ hS (resize σ d φ) i = dual ν σ hS φ (i+d) := by
  change σ.kernel ν hS (weight (OrthogonalAction.reflect (resize σ d φ))) i = _
  rw [← resize_reflect,resize_weight,σ.kernel_expand ν hS hν]
  rfl

theorem dual_step (φ : Kernel e) (j n : ℕ) (x : Hilbert μ) :
    dual ν σ hS φ ((n:ℤ)-↑(j+1)) x - dual ν σ hS φ ((n:ℤ)-j) x =
      dual ν σ hS (resize σ (-1) φ - φ) ((n:ℤ)-j) x := by
  rw [← dualTest_val ν σ hS _ x (_ - _),map_sub,dualTest_val,dualTest_val,dual_resize ν σ hS hν,
    show (n:ℤ)-↑(j+1) = n-j+(-1 : ℤ) by omega]

theorem dual_telescope (φ : Kernel e) (m n : ℕ) (x : Hilbert μ) :
    dual ν σ hS φ ((n:ℤ)-m) x =
      dual ν σ hS φ n x + ∑ j ∈ Finset.range m,
        dual ν σ hS (resize σ (-1) φ - φ) ((n:ℤ)-j) x := by
  simp_rw [← dual_step ν σ hS hν]
  have z := Finset.sum_range_sub (fun j : ℕ => dual ν σ hS φ ((n:ℤ)-j) x) m
  rw [z,Nat.cast_zero,sub_zero,add_sub_cancel]

end QINilpotent.PaperI.Returns
