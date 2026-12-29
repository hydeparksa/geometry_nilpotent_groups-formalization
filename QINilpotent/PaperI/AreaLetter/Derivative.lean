module

public import QINilpotent.PaperI.AreaLetter.Replacement

/-! The unit derivative of a sampled increment is the shifted velocity times the physical length. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

open Estimates Transfer PaperII.Weak Measure

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {X : L}
    {a d u v w r s l m : ℝ} {S : Action G (Hilbert μ)} {σ : DyadicLaw G}
    {x y z : Hilbert μ} {f k : G → Hilbert μ}

namespace Letter
variable (I : Letter e σ S X a)

include I

theorem derivative (h : Velocity e S X f x) (n : ℕ) (g : G) :
    HasDerivAt (fun t : ℝ => sample σ f n (g * e.exp (t • X)))
      ((2^n:ℝ)^a • shifted σ S x n g) 0 := by
  let c := (2^n:ℝ)^a
  have hh := (h (σ.act n g)).scomp_of_eq (0:ℝ) ((hasDerivAt_id' (0:ℝ)).const_mul c)
    (mul_zero c).symm
  simp only [sample,map_mul,I.dilation,shifted]
  simpa only [mul_one] using! hh

variable [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] (ν : Measure G)
    [IsFiniteMeasureOnCompacts ν] [SFinite ν] [ν.IsMulRightInvariant]

theorem weak_derivative (law : smoothLaw e) (hf : Continuous f) (h : Velocity e S X f x)
    (n : ℕ) (φ : Kernel e) :
    D law X (paired ν (sample σ f) (sample_cont σ hf)) n φ =
      (2^n:ℝ)^a • pair ν (shifted σ S x n) (shifted_cont σ I.strong x n) φ := by
  have hp := by_parts law ν (sample_cont σ hf n)
    ((shifted_cont σ I.strong x n).const_smul ((2^n:ℝ)^a)) X (I.derivative h n) φ
  rw [D_apply,paired,← hp,pair_apply,pair_apply,← integral_smul]
  exact integral_congr_ae (Eventually.of_forall fun g =>
    smul_comm (φ.val g) ((2^n:ℝ)^a) (shifted σ S x n g))

theorem at_height (law : smoothLaw e) (hf : Continuous f) (h : Velocity e S X f x)
    (n : ℕ) (φ : Kernel e) :
    D law X (atHeight a (paired ν (sample σ f) (sample_cont σ hf))) n φ =
      pair ν (shifted σ S x n) (shifted_cont σ I.strong x n) φ := by
  rw [D_apply,atHeight_apply,← smul_neg,
    ← D_apply law X, I.weak_derivative ν law hf h,
    inv_smul_smul₀ (by positivity : (2^n:ℝ)^a ≠ 0)]

end Letter

end QINilpotent.PaperI.Areas
