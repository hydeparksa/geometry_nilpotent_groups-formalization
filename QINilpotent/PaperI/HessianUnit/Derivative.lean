module

public import QINilpotent.PaperI.HessianUnit.Observation

/-! One unit derivative lowers the height by the physical length exponent. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure

variable {Ω G L U : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {X Y : L} [AddCommGroup U] [Module ℝ U]
    {T : Triple U ℝ} {S : Action G (Hilbert μ)} {R : Potential S T} {A B : Coefficients Ω U}
variable {f g h : G → Ω → ℝ} [MeasurableSpace G] [BorelSpace G] (ν : Measure G)
    [IsFiniteMeasureOnCompacts ν] (σ : DyadicLaw G) {a b d : ℝ}
variable [IsTopologicalGroup G] [SFinite ν] [ν.IsMulRightInvariant]
    (law : smoothLaw e) (I : Letter e σ S X a) (J : Letter e σ S Y b)

include I in
omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] in
theorem sample_rate (u : Varies μ f) (v : Varies μ g)
    (hd : ∀ x, Rate μ (fun t => f (x * e.exp (t • X))) (f x) (g x)) (n : ℕ) (x : G) :
    HasDerivAt (fun t : ℝ => sample σ u.field n (x * e.exp (t • X)))
      ((2^n:ℝ)^a • sample σ v.field n x) 0 := by
  let c := (2^n:ℝ)^a
  have hh := (u.derivative v _ _ (hd (σ.act n x))).scomp_of_eq (0:ℝ)
    ((hasDerivAt_id' (0:ℝ)).const_mul c) (mul_zero c).symm
  simp only [sample,map_mul,I.dilation]
  simpa only [mul_one] using! hh

include I in
theorem observe_derivative (u : Varies μ f) (v : Varies μ g)
    (hd : ∀ x, Rate μ (fun t => f (x * e.exp (t • X))) (f x) (g x)) (r : ℝ) :
    Estimates.D law X (observe ν σ e r u) = observe ν σ e (r-a) v := by
  funext n
  apply LinearMap.ext
  intro φ
  have he := Areas.by_parts law ν (sample_cont σ u.continuous n)
    ((sample_cont σ v.continuous n).const_smul ((2^n:ℝ)^a)) X (sample_rate σ I u v hd n) φ
  have hh : -Transfer.pair ν _ (sample_cont σ u.continuous n) (testField law univ X φ) =
      (2^n:ℝ)^a • Transfer.pair ν _ (sample_cont σ v.continuous n) φ := by
    rw [← he,pair_apply,pair_apply,← integral_smul]
    exact integral_congr_ae (Eventually.of_forall fun x =>
      smul_comm (φ.val x) ((2^n:ℝ)^a) _)
  rw [D_apply,observe,observe,atHeight_apply,atHeight_apply,← smul_neg,
    paired,paired,hh,smul_smul,Real.rpow_sub (by positivity),inv_div,div_eq_mul_inv,mul_comm]

end QINilpotent.PaperI.Powers
