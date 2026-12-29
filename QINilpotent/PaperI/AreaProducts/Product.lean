module

public import QINilpotent.PaperI.AreaReplacement.Theorem
public import QINilpotent.PaperI.SpatialFourth.Action

/-! Products of fields with all finite moments and Hölder's inequality. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

variable {x y z : Hilbert μ} {K J : ℝ≥0∞ → ℝ}

noncomputable def fourth (x : Hilbert μ) : Fourth μ := by
  classical
  exact if h : MemLp x 4 μ then h.toLp x else 0

theorem fourth_ae (h : All x) : ⇑(fourth x) =ᵐ[μ] x := by
  unfold fourth
  rw [dite_eq_left (h 4 (by norm_num))]
  exact MemLp.coeFn_toLp _

theorem embed_fourth [IsProbabilityMeasure μ] (h : All x) : embed (fourth x) = x :=
  Lp.ext ((embed_ae _).trans (fourth_ae h))

theorem fourth_embed [IsProbabilityMeasure μ] (x : Fourth μ) : fourth (embed x) = x := by
  have hh := (memLp_congr_ae (embed_ae x)).mpr (Lp.memLp x)
  unfold fourth
  rw [dite_eq_left hh]
  exact Lp.ext ((MemLp.coeFn_toLp _).trans (embed_ae x))

noncomputable def product (x y : Hilbert μ) : Hilbert μ := times (fourth x) (fourth y)

theorem product_ae (hx : All x) (hy : All y) :
    ⇑(product x y) =ᵐ[μ] fun ω => x ω * y ω :=
  (times_ae _ _).trans ((fourth_ae hx).mul (fourth_ae hy))

theorem product_all (hx : All x) (hy : All y) : All (product x y) :=
  HasMoments.congr (HasMoments.smul hx hy) (product_ae hx hy).symm

theorem Bound.product (hx : Bound K x) (hy : Bound J y) :
    Bound (fun p => K (2*p)*J (2*p)) (Areas.product x y) := by
  refine ⟨product_all hx.all hy.all, fun p hp ht => ?_⟩
  have hp' := hp.trans (le_mul_of_one_le_left' (by norm_num : (1:ℝ≥0∞) ≤ 2))
  have a := hx.le _ hp' (finite_twice ht)
  have b := hy.le _ hp' (finite_twice ht)
  rw [size,lp_ae _ (product_ae hx.all hy.all)]
  exact (lp_smul hx.all hy.all ht).trans (mul_le_mul a b (positive _ _) ((positive _ _).trans a))

theorem holder (h : Allowance K) (j : Allowance J) :
    Allowance (fun p => K (2*p)*J (2*p)) :=
  ⟨fun _ => mul_nonneg (h.nonneg _) (j.nonneg _),
    h.cost.double.mul j.cost.double (fun _ => j.nonneg _)⟩

end QINilpotent.PaperI.Areas
