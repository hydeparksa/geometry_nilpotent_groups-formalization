module

public import QINilpotent.PaperI.ReturnFixed.Joint

/-! Even with an arbitrary old polynomial cost, a limiting rescaled mass-zero average is invariant. Along each horizontal flow a sufficiently high derivative vanishes in the limit. -/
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
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ}
    {φ ψ : Kernel e} {m : ℕ}
variable [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
    [IsHaarMeasure ν]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Action G (Hilbert μ)} {x y : Hilbert μ} {f : G → Hilbert μ}
    {s : ℝ} {α : ι → Hilbert μ}
variable [FiniteDimensional ℝ L] [IsProbabilityMeasure μ]
    {K : ℝ≥0∞ → ℝ} {a₀ b k : ℝ} {d : Mode}
variable [IsInvInvariant ν] [IsMulRightInvariant ν]
    (l : Letters σ e w a) (hf : Continuous f) (law : smoothLaw e)
    (add : ∀ g h, f (g*h) = f g + S.T g (f h)) (old : BoxCost k (sample σ f))

omit [MeasurableSpace G] [BorelSpace G] [FiniteDimensional ℝ L] in
noncomputable def jets (law : smoothLaw e) (x : L) (φ : Kernel e) : ℕ → Kernel e
  | 0 => φ
  | b+1 => diff law x (jets law x φ b)

omit [FiniteDimensional ℝ L] in
theorem jets_mass (h : (∫ y, φ.val y ∂ν) = 0) (v : L) (b : ℕ) :
    (∫ y, (jets law v φ b).val y ∂ν) = 0 := by
  cases b
  · exact h
  · exact OrthogonalAction.integral_diff ν law _ _

noncomputable def scaledJet (ν : Measure G) [IsHaarMeasure ν]
    (σ : DyadicLaw G) (hf : Continuous f) (law : smoothLaw e)
    (v : L) (a s : ℝ) (φ : Kernel e) (n b : ℕ) :=
  ((2^n : ℝ)^(s+b*a))⁻¹ • sampled e ν σ f hf n (jets law v φ b)

omit [IsProbabilityMeasure μ] in
include l add in
theorem scaledJet_deriv (h : (∫ y, φ.val y ∂ν) = 0) (j : ι) (s : ℝ) (n b : ℕ) :
    Generator S e (w j) (scaledJet ν σ hf law (w j) (a j) s φ n b)
      (scaledJet ν σ hf law (w j) (a j) s φ n (b+1)) := by
  have t := (generator_sampled l hf law add j (jets_mass law h (w j) b) n).smul
    (((2^n : ℝ)^(s+b*a j))⁻¹)
  rw [smul_smul,← mul_inv,← Real.rpow_add (by positivity)] at t
  simpa only [scaledJet,jets,Nat.cast_succ,add_mul,one_mul,add_assoc] using t

omit [IsProbabilityMeasure μ] in
theorem Paid.lowered {u : ℕ → Hilbert μ} (h : Paid d k u) (b : ℝ) :
    Paid d (k-b) (lower b u) := by
  have a : lower (k-b) (lower b u) = lower k u := by
    funext n
    rw [lower,lower,lower,smul_smul,← mul_inv,← Real.rpow_add (by positivity),sub_add_cancel]
  unfold Paid
  rw [a]
  exact h

include l law add old in
theorem limit_line (h : (∫ y, φ.val y ∂ν) = 0)
    (hx : Tendsto (lower s (fun n => sampled e ν σ f hf n φ)) atTop (𝓝 x))
    (j : ι) (t : ℝ) :
    S.T (e.exp (t • w j)) x = x := by
  obtain ⟨b,hb⟩ := exists_nat_gt ((k-s)/a j)
  have he : k - (s+b*a j) < 0 := by linarith [(div_lt_iff₀ (l.positive j)).mp hb]
  refine difference_limit (scaledJet_deriv l hf law add h j s)
    (m := b) ?_ ?_ t
  · simpa only [scaledJet,Nat.cast_zero,zero_mul,add_zero,jets] using! hx
  · exact ((sampled_cost ν hf old (jets law (w j) φ b)).lowered _).vanishes he

end QINilpotent.PaperI.Returns
