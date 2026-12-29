module

public import QINilpotent.PaperI.ListDilation.Action

/-! A fixed support and a first-order bound for a family of kernels.
The reversal has the same bounds because inversion is negation. -/
@[expose] public section
namespace QINilpotent.PaperI.Transfer
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Measure PaperII
open scoped CompactlySupported ContDiff

variable {G : Type*} [Group G] [TopologicalSpace G]
    {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {σ : DyadicLaw G}
variable {D ρ R N : ℝ} {f k : C_c(G, ℝ)}

def disc (e : ExpChart G L) (R : ℝ) : Set G := {g | ‖e.exp.symm g‖ ≤ R}

theorem mem_disc {g : G} : g ∈ disc e R ↔ ‖e.exp.symm g‖ ≤ R := Iff.rfl

theorem compact_disc [FiniteDimensional ℝ L] (e : ExpChart G L) (R : ℝ) :
    IsCompact (disc e R) := by
  have eq : disc e R = e.exp '' Metric.closedBall 0 R := by
    ext g
    simp [disc,Homeomorph.image_eq_preimage_symm]
  rw [eq]
  exact (isCompact_closedBall _ _).image e.exp.continuous

theorem inv_log (e : ExpChart G L) (g : G) : e.exp.symm g⁻¹ = -e.exp.symm g := by
  apply e.exp.injective
  simp only [e.exp.apply_symm_apply,e.neg]

theorem disc_inv {g : G} (h : g ∈ disc e R) : g⁻¹ ∈ disc e R := by
  rwa [mem_disc,inv_log,norm_neg]

structure Regular (e : ExpChart G L) (R N : ℝ) (f : C_c(G, ℝ)) : Prop where
  outside : ∀ g ∉ disc e R, f g = 0
  finite : ∀ g, |f g| ≤ N
  lip : ∀ g h, |f g - f h| ≤ N * ‖e.exp.symm g - e.exp.symm h‖

namespace Regular

theorem nonneg (h : Regular e R N f) : 0 ≤ N := (abs_nonneg _).trans (h.finite 1)

theorem mono (h : Regular e R N f) {R' N' : ℝ} (r : R ≤ R') (n : N ≤ N') :
    Regular e R' N' f where
  outside _ hg := h.outside _ (fun eg => hg ((mem_disc.mp eg).trans r))
  finite g := (h.finite g).trans n
  lip g k := (h.lip g k).trans (mul_le_mul_of_nonneg_right n (norm_nonneg _))

theorem reverse [IsTopologicalGroup G] (h : Regular e R N f) : Regular e R N (reflect f) where
  outside g hg := h.outside _ (fun eg => hg (by simpa only [inv_inv] using disc_inv eg))
  finite g := h.finite _
  lip g k := by
    simpa only [reflect_val,inv_log,neg_sub_neg,norm_sub_rev] using h.lip g⁻¹ k⁻¹

theorem scale (h : Regular e R N f) (a : ℝ) : Regular e R (|a| * N) (a • f) where
  outside g hg := by simp [h.outside _ hg]
  finite g := by
    change |a * f g| ≤ _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (h.finite _) (abs_nonneg _)
  lip g k := by
    change |a * f g - a * f k| ≤ _
    rw [← mul_sub,abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.lip _ _) (abs_nonneg _)

theorem mass [FiniteDimensional ℝ L] [MeasurableSpace G] [BorelSpace G] [T2Space G]
    (h : Regular e R N f) (ν : Measure G) [IsFiniteMeasureOnCompacts ν] :
    massAbs ν f ≤ ν.real (disc e R) * N := by
  have eq (g : G) (hg : g ∉ disc e R) : |f g| = 0 := by rw [h.outside g hg,abs_zero]
  rw [massAbs,← setIntegral_eq_integral_of_forall_compl_eq_zero eq]
  have hv := (compact_disc e R).measure_lt_top (μ := ν)
  apply le_trans (integral_mono ((weight_int ν f).norm.integrableOn)
    (integrableOn_const hv.ne) (fun g => h.finite g))
  rw [setIntegral_const,smul_eq_mul]

end Regular

end QINilpotent.PaperI.Transfer
