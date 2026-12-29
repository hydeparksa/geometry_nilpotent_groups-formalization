module

public import QINilpotent.PaperI.UpperAxes.Choice

/-! At a fixed physical exponent the first readings form a linear subspace. -/
@[expose] public section
namespace QINilpotent.PaperI.Upper
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Ordered
open scoped RealInnerProductSpace

variable {U : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
    {Ω G L : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {σ : DyadicLaw G} {X : L} {a s : ℝ} {S : Action G (Hilbert μ)}
    (R : Potential S T)

def raySpace (e : ExpChart G L) (X : L) (s : ℝ) : Submodule ℝ (Dual ℝ U) where
  carrier := {l | Ordered.Ray e R.row X l s}
  zero_mem' := by
    refine ⟨_,Allowance.const 0 le_rfl,fun _ _ _ _ _ _ _ => ?_⟩
    have he (g : G) : R.row 0 g = 0 := by
      simpa only [zero_smul] using R.row_scale 0 0 g
    dsimp only
    rw [he,zero,zero_mul]
  add_mem' := by
    rintro l m ⟨K,hK,k⟩ ⟨J,hJ,h⟩
    refine ⟨_,hK.add hJ,fun r hr t ht p hp he => ?_⟩
    dsimp only
    rw [R.row_sum,add_mul]
    exact (size_add ((R.regular l).all _) (le_trans (by norm_num) hp) he _).trans
      (add_le_add (k r hr t ht p hp he) (h r hr t ht p hp he))
  smul_mem' := by
    rintro b l ⟨K,hK,k⟩
    refine ⟨_,hK.scale (abs_nonneg b),fun r hr t ht p hp he => ?_⟩
    dsimp only
    rw [R.row_scale,size_smul]
    exact (mul_le_mul_of_nonneg_left (k r hr t ht p hp he) (abs_nonneg b)).trans (mul_assoc _ _ _).ge

end QINilpotent.PaperI.Upper
