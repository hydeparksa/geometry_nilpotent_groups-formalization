module

public import QINilpotent.PaperI.ReturnSeries.Approximation

/-! Move a physical derivative across the inner product. The price is the ratio of the two physical lengths, so it is important to choose the direction. -/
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
variable [IsInvInvariant ν] [FiniteDimensional ℝ L]
    (l : Letters σ e w a) (hS : S.Strong) (law : smoothLaw e)
    (hf : Continuous f) (add : ∀ g h, f (g*h) = f g + S.T g (f h))

omit [FiniteDimensional ℝ L] [IsInvInvariant ν] [IsTopologicalGroup G] in
theorem kernel_smoothAt (i : ℤ) (g : G) (φ : Kernel e) (x : Hilbert μ) :
    smoothAt ν σ (fun y => S.T y x) i g φ = S.T g (σ.kernel ν hS (weight φ) i x) := by
  rw [σ.kernel_apply,← (S.T g).integral_comp_comm (σ.kernel_int ν hS (weight φ) i x)]
  exact integral_congr_ae (ae_of_all _ fun y => by simp only [S.mul,map_smul,weight_val])

include l in
theorem kernel_deriv (i : ℤ) (j : ι) (φ : Kernel e) (x : Hilbert μ) :
    Generator S e (w j) (σ.kernel ν hS (weight φ) i x)
      (((2^i : ℝ)^a j)⁻¹ • σ.kernel ν hS (weight (diff law (w j) φ)) i x) := by
  have b := smoothAt_deriv ν law l (hS x) i 1 j φ 0
  simpa only [one_mul,zero_smul,e.zero,kernel_smoothAt hS,S.one] using! b

include l add

theorem crossing (j : ι) (i : ℤ) (n : ℕ) (φ : Kernel e) (hm : ∫ g, ψ.val g ∂ν = 0) :
    ((2^i : ℝ)^a j)⁻¹ • dual ν σ hS (diff law (w j) φ) i (sampled e ν σ f hf n ψ) =
      -(((2^n : ℝ)^a j)⁻¹ • dual ν σ hS φ i (sampled e ν σ f hf n (diff law (w j) ψ))) := by
  apply ext_inner_left ℝ
  intro x
  have b := (kernel_deriv (ν := ν) l hS law i j φ x).skew
    (generator_sampled l hf law add j hm n)
  simpa only [real_inner_smul_left,inner_smul_right,inner_neg_right,inner_dual] using b

theorem diagonal_transfer (j : ι) (n : ℕ) (φ : Kernel e) (hm : ∫ g, ψ.val g ∂ν = 0) :
    dual ν σ hS φ n (sampled e ν σ f hf n (diff law (w j) ψ)) =
      -dual ν σ hS (diff law (w j) φ) n (sampled e ν σ f hf n ψ) := by
  have b := crossing l hS law hf add j n n φ hm
  rw [zpow_natCast,← smul_neg,inv_smul_eq_iff₀ (by positivity),
    smul_inv_smul₀ (by positivity : (2^n : ℝ)^a j ≠ 0)] at b
  rw [b,neg_neg]

theorem fine_transfer (j : ι) (d n : ℕ) (φ : Kernel e) (hm : ∫ g, ψ.val g ∂ν = 0) :
    dual ν σ hS (diff law (w j) φ) ((n:ℤ)-d) (sampled e ν σ f hf n ψ) =
      (((2 : ℝ)^a j)⁻¹)^d •
        (-dual ν σ hS φ ((n:ℤ)-d) (sampled e ν σ f hf n (diff law (w j) ψ))) := by
  have b := crossing l hS law hf add j ((n:ℤ)-d) n φ hm
  rw [← smul_neg,inv_smul_eq_iff₀ (by positivity),smul_smul] at b
  have e : (2^((n:ℤ)-d) : ℝ)^a j * ((2^n : ℝ)^a j)⁻¹ = (((2 : ℝ)^a j)⁻¹)^d := by
    rw [sub_eq_add_neg,length_add,length_neg,zpow_natCast,mul_comm _ (((2 : ℝ)^a j)⁻¹ ^ d),
      mul_assoc,mul_inv_cancel₀ (by positivity),mul_one]
  rw [e] at b
  exact b

end QINilpotent.PaperI.Returns
