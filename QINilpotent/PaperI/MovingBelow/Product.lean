module

public import QINilpotent.PaperI.MovingBelow.Step
public import QINilpotent.PaperI.MovingProduct.Basic

/-! The expected value of a product of finitely many smoothed entries approaches the product of their deterministic limits. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric Measure
open scoped NNReal

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [T2Space Ω]
    [SecondCountableTopology Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
variable {X L : Type*} [Group X] [MetricSpace X] [LocallyCompactSpace X]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart X L}
    [MeasurableSpace X] [BorelSpace X] (ν : Measure X) [IsHaarMeasure ν] [SFinite ν]

variable {ι : Type*} (ψ : ι → Kernel e) (f : ι → ℕ → X → Ω → ℝ) (a : ι → X → ℝ)
    (b : ι → X → ℝ) (cb : ∀ i, Continuous (b i))
    (cf : ∀ i j, Continuous (Function.uncurry (f i j)))
    (bf : ∀ i j y ω, |f i j y ω| ≤ b i y)
    (lim : ∀ i y, MomentLimit μ atTop (fun j => f i j y) (a i y))
    {B : ℝ} (cost : ∀ i j ω, |test ν (ψ i) (fun y => f i j y ω)| ≤ B)

include cb cf bf lim cost

theorem product_with_factor (s : Finset ι) {w : ℕ → Ω → ℝ} {u A : ℝ}
    (cw : ∀ i, Continuous (w i)) (bw : ∀ j ω, |w j ω| ≤ A)
    (hw : MomentLimit μ atTop w u) :
    Tendsto (fun j => ∫ ω, w j ω * ∏ i ∈ s, test ν (ψ i) (fun y => f i j y ω) ∂μ)
      atTop (𝓝 (u * ∏ i ∈ s, test ν (ψ i) (a i))) := by
  classical
  induction s using Finset.induction_on generalizing w u A with
  | empty => simpa only [Finset.prod_empty,mul_one] using integral_of_moments μ cw hw
  | @insert i s hi ih =>
    let g (j : ℕ) (ω : Ω) := ∏ k ∈ s, test ν (ψ k) (fun y => f k j y ω)
    have cg (j : ℕ) : Continuous (g j) :=
      continuous_finsetProd _ fun k _ => test_continuous ν _
        ((cf k j).comp continuous_swap)
    have bg (j : ℕ) (ω : Ω) : |g j ω| ≤ B ^ s.card :=
      prod_bound _ fun k _ => cost k j ω
    let d := ∏ k ∈ s, test ν (ψ k) (a k)
    have h (y : X) : Tendsto (fun j => ∫ ω, w j ω * f i j y ω * g j ω ∂μ) atTop
        (𝓝 (u * a i y * d)) := by
      refine ih (w := fun j ω => w j ω * f i j y ω) (A := A * b i y) ?_ ?_ (hw.smul (lim i y))
      · intro j
        exact (cw j).mul ((cf i j).comp (continuous_const.prodMk continuous_id'))
      · intro j ω
        rw [abs_mul]
        exact mul_le_mul (bw j ω) (bf i j y ω) (abs_nonneg _) ((abs_nonneg _).trans (bw j ω))
    have endpt : test ν (ψ i) (fun y => u * a i y * d) = u * (test ν (ψ i) (a i) * d) := by
      simp only [test,← integral_mul_const,← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun _ => by ring)
    simp only [Finset.prod_insert hi]
    rw [← show test ν (ψ i) (fun y => u * a i y * d) =
      u * (test ν (ψ i) (a i) * ∏ k ∈ s, test ν (ψ k) (a k)) from endpt]
    exact peel_limit μ ν (ψ i) cw cg (cf i) (cb i) bw bg (bf i) h

theorem tests_product (s : Finset ι) :
    Tendsto (fun j => ∫ ω, ∏ i ∈ s, test ν (ψ i) (fun y => f i j y ω) ∂μ)
      atTop (𝓝 (∏ i ∈ s, test ν (ψ i) (a i))) := by
  simpa only [one_mul] using product_with_factor μ ν ψ f a b cb cf bf lim cost s
    (w := fun _ _ => 1) (A := 1) (fun _ => continuous_const) (by simp) (MomentLimit.const 1)

end QINilpotent.PaperI.Moving
