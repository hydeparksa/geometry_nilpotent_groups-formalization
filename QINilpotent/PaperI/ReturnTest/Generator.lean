module

public import QINilpotent.PaperI.ReturnTest.Additive

/-! Generator identities for signed averages. The action and the chart may live in different universes. -/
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
variable
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Action G (Hilbert μ)} {x y : Hilbert μ} {f : G → Hilbert μ}
    {s : ℝ} {α : ι → Hilbert μ}

def Generator (S : Action G (Hilbert μ)) (e : ExpChart G L) (v : L) (x y : Hilbert μ) :=
  HasDerivAt (fun t : ℝ => S.T (e.exp (t • v)) x) y 0

variable {v : L} {z z' : Hilbert μ}
omit [IsTopologicalGroup G] in
theorem Generator.smul (h : Generator S e v x y) (r : ℝ) :
    Generator S e v (r • x) (r • y) := by
  unfold Generator at *
  simp_rw [map_smul (S.T _)]
  exact h.const_smul r

omit [IsTopologicalGroup G] in
theorem Generator.skew (h : Generator S e v x y) (k : Generator S e v z z') :
    ⟪y,z⟫ = -⟪x,z'⟫ := by
  unfold Generator at *
  have hh := h.inner ℝ k
  simp only [zero_smul,e.zero,S.one,S.iso] at hh
  exact eq_neg_of_add_eq_zero_right (hh.unique (hasDerivAt_const _ _))

omit [IsTopologicalGroup G] in
theorem Generator.line (h : Generator S e v x y) (t : ℝ) :
    HasDerivAt (fun s : ℝ => S.T (e.exp (s • v)) x) (S.T (e.exp (t • v)) y) t := by
  unfold Generator at h
  have hh := (S.T (e.exp (t • v))).hasFDerivAt.comp_hasDerivAt (0:ℝ) h
  rw [hasDerivAt_iff_tendsto_slope_zero] at hh ⊢
  simpa only [Function.comp_def,zero_add,zero_smul,e.zero,S.one,e.line,S.mul] using hh

variable [FiniteDimensional ℝ L] [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
    [IsHaarMeasure ν] [IsInvInvariant ν]
    (l : Letters σ e w a) (hf : Continuous f) (law : smoothLaw e)

include l in
theorem sampled_deriv (j : ι) (φ : Kernel e) (n : ℕ) :
    HasDerivAt (fun t : ℝ => smoothAt ν σ f n (e.exp (t • w j)) φ)
      (residual ν σ hf law (w j) (a j) φ n) 0 := by
  have h := smoothAt_deriv ν law l hf n 1 j φ 0
  simp only [one_mul,zero_smul,e.zero,zpow_natCast,smoothAt_one ν σ hf] at h
  exact h

variable (add : ∀ g h, f (g*h) = f g + S.T g (f h))

include l add

theorem generator_sampled (j : ι) (hφ : (∫ y, φ.val y ∂ν) = 0) (n : ℕ) :
    Generator S e (w j) (sampled e ν σ f hf n φ)
      (((2^n : ℝ) ^ a j)⁻¹ • sampled e ν σ f hf n (diff law (w j) φ)) := by
  have h := sampled_deriv (ν := ν) l hf law j φ n
  simpa only [smoothAt_add hf add,hφ,zero_smul,zero_add] using! h

theorem generator_potential (j : ι) (hφ : (∫ y, φ.val y ∂ν) = 1)
    (hα : HasDerivAt (fun t : ℝ => f (e.exp (t • w j))) x 0) (n : ℕ) :
    Generator S e (w j) (potential ν σ hf φ n)
      (x - residual ν σ hf law (w j) (a j) φ n) := by
  have h := hα.fun_sub (sampled_deriv (ν := ν) l hf law j φ n)
  simpa only [smoothAt_add hf add,hφ,one_smul,sub_add_cancel_left,potential,Generator,map_neg] using! h

end QINilpotent.PaperI.Returns
