module

public import QINilpotent.PaperI.OrderedRay.Return

/-! The rows of a given power on one arm form a subspace. This lets
us recover all coordinates of a finite matrix from its entries. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Ordered
open Cuts Mark Scaling Powers Traces Transport
variable {U α : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Action G (Hilbert μ)} {X : α → L}
    {u : Dual ℝ U → G → Hilbert μ} {m : α → U}
    (sys : Powers.System S e X m T u)

include sys in
def raySpace (x : L) (s : ℝ) : Submodule ℝ (Dual ℝ U) where
  carrier := {l | Ray e u x l s}
  zero_mem' := by
    refine ⟨_,Allowance.const 0 le_rfl,fun _ _ _ _ p _ _ => ?_⟩
    rw [← sys.rows]
    have hz (g : G) : sys.R.row 0 g = 0 := by
      simpa only [zero_smul] using sys.R.row_scale 0 0 g
    simpa only [hz,zero_smul,abs_zero,zero_mul] using (size_smul p 0 (0 : Hilbert μ)).le
  add_mem' := by
    rintro l r ⟨A,hA,h⟩ ⟨B,hB,k⟩
    refine ⟨_,hA.add hB, fun R hR t ht p hp he => ?_⟩
    have hl := h R hR t ht p hp he
    have hr := k R hR t ht p hp he
    rw [← sys.rows l] at hl
    rw [← sys.rows r] at hr
    dsimp only
    rw [← sys.rows,sys.R.row_sum,add_mul]
    exact (size_add ((sys.R.regular l).all _) (le_trans (by norm_num) hp) he _).trans
      (add_le_add hl hr)
  smul_mem' := by
    rintro a l ⟨A,hA,h⟩
    refine ⟨_,hA.scale (abs_nonneg a), fun R hR t ht p hp he => ?_⟩
    dsimp only
    rw [← sys.rows,sys.R.row_scale,size_smul,sys.rows,mul_assoc]
    exact mul_le_mul_of_nonneg_left (h _ hR _ ht _ hp he) (abs_nonneg a)

theorem mem_raySpace (x : L) (s : ℝ) (l : Dual ℝ U) :
    l ∈ raySpace sys x s ↔ Ray e u x l s := Iff.rfl

end Ordered

end QINilpotent.PaperI
