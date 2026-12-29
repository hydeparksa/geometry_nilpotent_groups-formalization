module

public import QINilpotent.PaperI.SmoothWord.Divergence

/-! Integrating along the parameters transfers a physical derivative to the fixed kernel. -/
@[expose] public section
namespace QINilpotent.PaperI.Window
open Module Set
open Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ContDiff

universe u
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {c : ℕ} (C : CentralFiltration e c)

namespace Frame.Kernel
variable {n : ℕ} {F : Frame e n} (K : F.Kernel)

include C in
theorem transfer (x : L) (r : ℝ) {f : Params n → ℝ} (hf : Continuous f)
    (d : Params n → L →ₗ[ℝ] ℝ)
    (hc : ∀ i, Continuous fun z => d z (F.column i z r))
    (hd : ∀ i z, HasLineDerivAt ℝ f (d z (F.column i z r)) z (unit i)) :
    (∫ z, K.φ z * d z (r • x)) = -∫ z, K.div x z * f z := by
  let D (i : Fin n) (z : Params n) := d z (F.column i z r)
  have ih (i : Fin n) : Integrable (fun z => K.b x i z * D i z) volume :=
    (((K.b_smooth C x i).continuous).mul (hc i)).integrable_of_hasCompactSupport
      (K.compact_b x i).mul_right
  have ig (i : Fin n) : Integrable (fun z => K.partialAt x i z * f z) volume :=
    ((K.partial_cont C x i).mul hf).integrable_of_hasCompactSupport
      (K.compact_partial x i).mul_right
  have ibp (i : Fin n) :
      (∫ z, K.b x i z * D i z) = -∫ z, K.partialAt x i z * f z :=
    integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
      (f := K.b x i) (f' := K.partialAt x i) (g := f) (g' := D i) (v := unit i)
      (B := ContinuousLinearMap.mul ℝ ℝ) (ig i) (ih i)
      (((K.b_smooth C x i).continuous.mul hf).integrable_of_hasCompactSupport
        (K.compact_b x i).mul_right)
      (fun z _ => ((K.b_smooth C x i).differentiable (by simp) z).hasFDerivAt.hasLineDerivAt _)
      (fun z _ => hd i z)
  have eq (z : Params n) :
      K.φ z * d z (r • x) = ∑ i, K.b x i z * D i z := by
    simpa only [D,map_sum,map_smul,smul_eq_mul] using
      (congrArg (d z) (K.equation x z r)).symm
  simp_rw [eq,div,Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => ih i),integral_finsetSum _ (fun i _ => ig i)]
  simp_rw [ibp,Finset.sum_neg_distrib]

end Frame.Kernel

end QINilpotent.PaperI.Window
