module

public import QINilpotent.PaperI.EstimateEnergy.LocalBound

/-!
# Multiplication by a cut-off

The heat row satisfies a product rule with a spatial cross term.
Cauchy–Schwarz bounds the sum of the three local energies of a product
by the product of those energies, up to a numerical constant.
-/
@[expose] public section
namespace QINilpotent.PaperI.Estimates.Heat.Energy
open Set MeasureTheory Measure PaperII PaperII.Weak
open scoped ContDiff

variable {G L ι : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {f g : G → ℝ} (Y : L) (I : Finset ι) (X : ι → L)
    (law : smoothLaw e)

include law in
private theorem second_product (hf : smooth e f) (hg : smooth e g) (z : G) :
    field e Y (field e Y (fun x => f x * g x)) z =
      field e Y (field e Y f) z * g z + f z * field e Y (field e Y g) z +
        2 * (field e Y f z * field e Y g z) := by
  have prod : smooth e (fun x => f x * g x) := ContDiff.mul hf hg
  have df := field_zero law hf z Y
  have dg := field_zero law hg z Y
  have kf := field_zero law (hf.field law Y) z Y
  have kg := field_zero law (hg.field law Y) z Y
  have p := (kf.mul dg).add (df.mul kg)
  simp only [zero_smul,e.zero,mul_one] at p
  have a := field_zero law (prod.field law Y) z Y
  simp_rw [field_product Y law hf hg] at a
  exact (a.unique p).trans (by ring)

include law in
theorem heat_product (hf : smooth e f) (hg : smooth e g) (z : G) :
    heatRow e Y I X (fun x => f x * g x) z =
      heatRow e Y I X f z * g z + f z * heatRow e Y I X g z +
        2 * ∑ j ∈ I, field e (X j) f z * field e (X j) g z := by
  unfold heatRow
  simp_rw [field_product Y law hf hg,second_product _ law hf hg]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,
    ← Finset.mul_sum]
  ring

/-- Pointwise sum of squares of the function, heat row and spatial gradient. -/
noncomputable def coreSq (e : ExpChart G L) (Y : L) (I : Finset ι) (X : ι → L)
    (f : G → ℝ) (z : G) : ℝ :=
  (f z)^2 + (heatRow e Y I X f z)^2 + spatialSq e I X f z

theorem core_nonneg (e : ExpChart G L) (f : G → ℝ) (z : G) : 0 ≤ coreSq e Y I X f z := by
  unfold coreSq spatialSq
  positivity

include law in
theorem core_continuous (hf : smooth e f) : Continuous (coreSq e Y I X f) :=
  ((hf.continuous.pow 2).add ((heat_cont Y I X law hf).pow 2)).add (spatial_cont I X law hf)

private theorem scalar_product {a b c d P Q R s : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hs : s^2 ≤ P*Q) (hR : R ≤ 2*(P*c^2+a^2*Q)) :
    (a*c)^2 + (b*c+a*d+2*s)^2 + R ≤ 12 * (a^2+b^2+P) * (c^2+d^2+Q) := by
  have h : (b*c+a*d+2*s)^2 ≤ 3*((b*c)^2+(a*d)^2+(2*s)^2) := by
    nlinarith only [sq_nonneg (b*c-a*d),sq_nonneg (a*d-2*s),sq_nonneg (b*c-2*s)]
  nlinarith only [h,hs,hR,sq_nonneg (a*c),sq_nonneg (a*d),sq_nonneg (b*c),sq_nonneg (b*d),
    mul_nonneg (sq_nonneg a) hQ,mul_nonneg (sq_nonneg b) hQ,
    mul_nonneg hP (sq_nonneg c),mul_nonneg hP (sq_nonneg d)]

include law in
theorem core_product (hf : smooth e f) (hg : smooth e g) (z : G) :
    coreSq e Y I X (fun x => f x * g x) z ≤
      12 * coreSq e Y I X f z * coreSq e Y I X g z := by
  unfold coreSq spatialSq
  rw [heat_product Y I X law hf hg]
  apply scalar_product (by positivity) (by positivity)
    (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
  rw [Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [field_product _ law hf hg]
  nlinarith only [sq_nonneg (field e (X j) f z * g z - f z * field e (X j) g z)]

end QINilpotent.PaperI.Estimates.Heat.Energy
