module

public import QINilpotent.PaperI.ReturnTest.Moving

/-! The potential and its residual. Keeping the two kernels at a common scale makes cancellation transparent. -/
@[expose] public section
namespace QINilpotent.PaperI.Returns
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Measure Estimates Transfer
open PaperII (Dilations Stratified OrthogonalAction)
open PaperII.OrthogonalAction (diff)
open Areas (Bound BoxCost sample sample_cont paired shifted shifted_cont atHeight atHeight_apply)
open scoped CompactlySupported

variable {G L V ι : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {σ : DyadicLaw G} {w : ι → L} {a : ι → ℝ}
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ} {H : Stratified e δ i c}
    {φ ψ : Kernel e} {m : ℕ}
variable [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
    [IsHaarMeasure ν]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Action G (Hilbert μ)} {x y : Hilbert μ} {f : G → Hilbert μ}
    {s : ℝ} {α : ι → Hilbert μ}

theorem length_succ (n : ℕ) (u : ℝ) :
    (2^(n+1) : ℝ)^u = (2^n : ℝ)^u * (2 : ℝ)^u := by
  rw [pow_succ,Real.mul_rpow (by positivity) (by positivity)]

noncomputable def adjacent (σ : DyadicLaw G) (φ : Kernel e) := φ-resize σ 1 φ

noncomputable def potential (ν : Measure G) [IsHaarMeasure ν]
    (σ : DyadicLaw G) (hf : Continuous f) (φ : Kernel e) (n : ℕ) :=
  -sampled e ν σ f hf n φ

noncomputable def residual (ν : Measure G) [IsHaarMeasure ν]
    (σ : DyadicLaw G) (hf : Continuous f) (law : smoothLaw e)
    (v : L) (u : ℝ) (φ : Kernel e) (n : ℕ) :=
  ((2^n : ℝ)^u)⁻¹ • sampled e ν σ f hf n (diff law v φ)

variable [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L]
    (hν : IsAddHaarMeasure (ν.map e.exp.symm)) (hf : Continuous f) (law : smoothLaw e)

include hν in
omit [IsTopologicalGroup G] in
theorem potential_sub (σ : DyadicLaw G) (φ : Kernel e) (n : ℕ) :
    potential ν σ hf φ (n+1) - potential ν σ hf φ n =
      sampled e ν σ f hf n (adjacent σ φ) := by
  simp only [potential,sampled_succ σ hν hf n,adjacent,map_sub,neg_sub_neg]

include hν in
theorem residual_sub (l : Letters σ e w a) (j : ι) (φ : Kernel e) (n : ℕ) :
    residual ν σ hf law (w j) (a j) φ (n+1) - residual ν σ hf law (w j) (a j) φ n =
      -((2^n : ℝ)^a j)⁻¹ • sampled e ν σ f hf n (diff law (w j) (adjacent σ φ)) := by
  have t : (2 : ℝ)^a j ≠ 0 := by positivity
  simp only [residual,sampled_succ σ hν hf n,resize_diff,adjacent,map_sub,
    l.scale,zpow_one,diff_smul,map_smul,smul_smul,length_succ,neg_smul,smul_sub]
  rw [mul_inv,mul_assoc,inv_mul_cancel₀ t,mul_one,neg_sub_neg]

omit [IsTopologicalGroup G] [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L] in
theorem smoothAt_add (add : ∀ g h, f (g*h) = f g + S.T g (f h))
    (ν : Measure G) [IsHaarMeasure ν] (σ : DyadicLaw G)
    (n : ℕ) (g : G) (φ : Kernel e) :
    smoothAt ν σ f n g φ = (∫ y, φ.val y ∂ν) • f g + S.T g (sampled e ν σ f hf n φ) := by
  have h := pair_int ν _ (sample_cont σ hf n) φ
  have u := pair_int ν (fun _ => f g) continuous_const φ
  change _ = _ + S.T g (∫ y, φ.val y • sample σ f n y ∂ν)
  rw [← (S.T g).integral_comp_comm h,← integral_smul_const,
    ← integral_add u ((S.T g).integrable_comp h)]
  exact integral_congr_ae (ae_of_all _ fun y => by simp only [add,sample,smul_add,map_smul])

end QINilpotent.PaperI.Returns
