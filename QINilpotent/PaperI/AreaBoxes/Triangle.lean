module

public import QINilpotent.PaperI.AreaBoxes.Shifts

/-! The triangle inequality for random box norms, including dominated sums. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

open Estimates Transfer PaperII.Weak Measure

variable {G : Type*} [MetricSpace G] [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
    [IsFiniteMeasureOnCompacts ν] {B : Set G} {f g : G → Hilbert μ}
    {F U : ℕ → G → Hilbert μ}

variable {x y z : Hilbert μ} {k : G → Hilbert μ}

theorem product_triangle (hx : All x) (hy : All y) (hz : All z) (h : |z| ≤ |x| + |y|) :
    product z z ≤ product x x + (2:ℝ) • |product x y| + product y y := by
  apply (Lp.coeFn_le _ _).mp
  filter_upwards [Lp.coeFn_add (product x x + (2:ℝ) • |product x y|) (product y y),
    Lp.coeFn_add (product x x) ((2:ℝ) • |product x y|),Lp.coeFn_smul (2:ℝ) |product x y|,
    Lp.coeFn_abs (product x y),product_ae hx hx,product_ae hx hy,product_ae hy hy,
    product_ae hz hz,abs_le_ae h,Lp.coeFn_add |x| |y|,Lp.coeFn_abs x,Lp.coeFn_abs y]
    with ω a b c d e i j l m n p q
  simp only [n,p,q,Pi.add_apply] at m
  have hh := pow_le_pow_left₀ (abs_nonneg _) m 2
  rw [sq_abs,add_sq,sq_abs,sq_abs] at hh
  simp only [a,b,c,d,e,i,j,l,Pi.add_apply,Pi.smul_apply,smul_eq_mul,abs_mul]
  simpa only [pow_two,mul_assoc] using hh

variable [IsProbabilityMeasure μ]

theorem box_triangle (hB : IsCompact B) (hf : Regular f) (hg : Regular g) (hk : Regular k)
    (h : ∀ t ∈ B, |k t| ≤ |f t| + |g t|) :
    ∀ᵐ ω ∂μ, boxRoot ν B k ω ≤ boxRoot ν B f ω + boxRoot ν B g ω := by
  let X := ∫ y in B, product (f y) (f y) ∂ν
  let Y := ∫ y in B, |product (f y) (g y)| ∂ν
  let Z := ∫ y in B, product (g y) (g y) ∂ν
  have b := (hf.product hf).continuous.continuousOn.integrableOn_compact (μ := ν) hB
  have c := (abs_cont (hf.product hg).continuous).continuousOn.integrableOn_compact (μ := ν) hB
  have d := (hg.product hg).continuous.continuousOn.integrableOn_compact (μ := ν) hB
  have le : (∫ y in B, product (k y) (k y) ∂ν) ≤ X + (2:ℝ) • Y + Z := by
    unfold X Y Z
    erw [← integral_smul,← integral_add b (c.smul (2:ℝ)),← integral_add (b.add (c.smul (2:ℝ))) d]
    exact setIntegral_mono_on ((hk.product hk).continuous.continuousOn.integrableOn_compact hB)
      ((b.add (c.smul (2:ℝ))).add d) hB.measurableSet
      (fun y hy => product_triangle (hf.all y) (hg.all y) (hk.all y) (h _ hy))
  have nx : 0 ≤ X := integral_nonneg fun _ => product_nonneg (hf.all _)
  have nz : 0 ≤ Z := integral_nonneg fun _ => product_nonneg (hg.all _)
  filter_upwards [(Lp.coeFn_le _ _).mpr le,Lp.coeFn_add (X + (2:ℝ) • Y) Z,
    Lp.coeFn_add X ((2:ℝ) • Y),Lp.coeFn_smul (2:ℝ) Y,box_cauchy (ν := ν) hB hf hg,
    (Lp.coeFn_nonneg _).mpr nx,(Lp.coeFn_nonneg _).mpr nz] with ω hl a e i hc hx hz
  simp only [a,e,i,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hl
  change _ ≤ Real.sqrt (X ω) + Real.sqrt (Z ω)
  rw [boxRoot,Real.sqrt_le_iff,add_sq,Real.sq_sqrt hx,Real.sq_sqrt hz]
  refine ⟨by positivity,hl.trans (add_le_add (add_le_add le_rfl ?_) le_rfl)⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans hc) (by norm_num)

end QINilpotent.PaperI.Areas
