module

public import QINilpotent.PaperI.ListTransfer.Compact
public import QINilpotent.PaperI.EstimateTests.Size
public import QINilpotent.PaperI.ListPair.Basic

/-! Smooth tests as convolution kernels. Uniform support and one
ordinary derivative control the transfer constants. -/
@[expose] public section
namespace QINilpotent.PaperI.Transfer
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Measure PaperII
open scoped CompactlySupported

open Estimates

variable {G : Type*} [Group G] [MetricSpace G]
    {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {σ : DyadicLaw G} {φ : Kernel e}

noncomputable def weight : Kernel e →ₗ[ℝ] C_c(G, ℝ) where
  toFun φ := ⟨⟨φ.val,test_cont φ⟩,test_compact φ⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem weight_val (φ : Kernel e) (g : G) : weight φ g = φ.val g := rfl

theorem weight_small {R N : ℝ} (out : ∀ g ∉ disc e R, φ.val g = 0)
    (m : SmallTest 1 N φ) : Regular e R N (weight φ) where
  outside := out
  finite g := by
    simpa only [norm_iteratedFDeriv_zero,value,e.exp.apply_symm_apply,Real.norm_eq_abs,
      weight_val] using m 0 (by decide) (e.exp.symm g)
  lip g h := by
    have d (x : L) (_ : x ∈ (univ : Set L)) : ‖fderiv ℝ (value φ) x‖ ≤ N := by
      simpa only [norm_iteratedFDeriv_one] using m 1 le_rfl x
    have b := convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => (value_smooth φ).differentiable (by simp) x) d
      (mem_univ (e.exp.symm h)) (mem_univ (e.exp.symm g))
    simpa only [value,e.exp.apply_symm_apply,Real.norm_eq_abs,weight_val] using b

theorem weight_regular (φ : Kernel e) : ∃ R N, Regular e R N (weight φ) := by
  obtain ⟨R,_,r⟩ := disc_large e (test_compact φ).isCompact
  obtain ⟨N,_,h⟩ := exists_smallTest φ 1
  exact ⟨R,N,weight_small (fun _ hg =>
    image_eq_zero_of_notMem_tsupport (fun m => hg (r m))) h⟩

theorem weight_family (e : ExpChart G L) {K : Set L} (hK : IsCompact K) : ∃ R : ℝ,
    ∀ {φ : Kernel e}, Supported K φ → ∀ {N : ℝ}, SmallTest 1 N φ → Regular e R N (weight φ) := by
  obtain ⟨R,_,r⟩ := disc_large e (hK.image e.exp.continuous)
  refine ⟨R,fun {φ} hs _ m => weight_small ?_ m⟩
  intro g hg
  have b : e.exp.symm g ∉ tsupport (value φ) := fun h =>
    hg (r ⟨_,hs h,e.exp.apply_symm_apply _⟩)
  simpa only [value,e.exp.apply_symm_apply] using image_eq_zero_of_notMem_tsupport b

variable [MeasurableSpace G] [BorelSpace G] [MeasurableSpace L] [BorelSpace L]
    {ν : Measure G}

theorem weight_mass (hν : IsAddHaarMeasure (ν.map e.exp.symm)) (φ : Kernel e) :
    (∫ g, weight φ g ∂ν) = mass (ν.map e.exp.symm) φ := by
  simp only [mass,e.exp.symm.measurableEmbedding.integral_map,value,e.exp.apply_symm_apply,
    weight_val]

theorem weight_cancel (hν : IsAddHaarMeasure (ν.map e.exp.symm))
    (h : Cancels (ν.map e.exp.symm) 1 φ) : ∫ g, weight φ g ∂ν = 0 :=
  (weight_mass hν φ).trans h.mass_eq

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Action G (Hilbert μ)} [IsFiniteMeasureOnCompacts ν]

omit [MeasurableSpace L] [BorelSpace L] in
theorem DyadicLaw.kernel_pair (σ : DyadicLaw G) (hS : S.Strong) (φ : Kernel e)
    (i : ℤ) (x : Hilbert μ) :
    σ.kernel ν hS (weight φ) i x =
      pair ν (fun g => S.T (σ.act i g) x) ((hS x).comp (σ.cont i)) φ := rfl

end QINilpotent.PaperI.Transfer
