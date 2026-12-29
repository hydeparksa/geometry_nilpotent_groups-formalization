module

public import QINilpotent.PaperI.ListKernel.Moment

/-! Order estimates and preservation of moments for an individual convolution. -/
@[expose] public section
namespace QINilpotent.PaperI.Transfer
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Measure
open scoped CompactlySupported

variable {Ω G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    {ν : Measure G} [IsFiniteMeasureOnCompacts ν]
    {S : Action G (Hilbert μ)} {x y : Hilbert μ} {f k : C_c(G, ℝ)}

theorem abs_smul_eq (a : ℝ) (x : Hilbert μ) : |a • x| = |a| • |x| := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_abs (a • x),Lp.coeFn_smul a x,Lp.coeFn_smul |a| |x|,
    Lp.coeFn_abs x] with ω e u k b
  rw [e,u,k,Pi.smul_apply,Pi.smul_apply,b,smul_eq_mul,smul_eq_mul,abs_mul]

omit [Group G] [TopologicalSpace G] [BorelSpace G] [IsFiniteMeasureOnCompacts ν] in
theorem abs_integral {u v : G → Hilbert μ} (hi : Integrable u ν) (hj : Integrable v ν)
    (b : ∀ a, |u a| ≤ v a) : |∫ a, u a ∂ν| ≤ ∫ a, v a ∂ν := by
  refine sup_le (integral_mono hi hj fun a => (le_abs_self _).trans (b a)) ?_
  rw [← integral_neg]
  exact integral_mono hi.neg hj fun a => (neg_le_abs _).trans (b a)

variable (ν) (hS : S.Strong) (P : Spatial S)
include P

theorem convolve_pos (hf : ∀ g, 0 ≤ f g) (hx : 0 ≤ x) : 0 ≤ convolve ν hS f x :=
  integral_nonneg fun g => smul_nonneg (hf g) (P.nonneg _ hx)

theorem convolve_dominate {a : ℝ} (b : ∀ g, |f g| ≤ a * k g) (x : Hilbert μ) :
    |convolve ν hS f x| ≤ a • convolve ν hS k |x| := by
  rw [convolve_apply,convolve_apply,← integral_smul]
  apply abs_integral (weighted_int ν hS _ _) (Integrable.smul a (weighted_int ν hS k |x|))
  intro g
  rw [abs_smul_eq,P.abs,Pi.smul_apply,← mul_smul]
  exact smul_le_smul_of_nonneg_right (b g) (P.nonneg _ (abs_nonneg _))

theorem convolve_const [IsFiniteMeasure μ] (f : C_c(G, ℝ)) (c : ℝ) :
    convolve ν hS f (Lp.const 2 μ c) = Lp.const 2 μ ((∫ g, f g ∂ν) * c) := by
  rw [convolve_apply]
  simp_rw [P.const]
  rw [integral_smul_const]
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul (∫ g, f g ∂ν) (Lp.const 2 μ c),Lp.coeFn_const 2 μ c,
    Lp.coeFn_const 2 μ ((∫ g, f g ∂ν) * c)] with ω e m n
  rw [e,n,Pi.smul_apply,m]
  rfl

theorem convolve_moments [IsProbabilityMeasure μ] (f : C_c(G, ℝ))
    (mx : HasMoments μ (x : Ω → ℝ)) : HasMoments μ (convolve ν hS f x : Ω → ℝ) := by
  obtain ⟨C,b⟩ := f.hasCompactSupport'.exists_bound_of_continuous f.continuous
  have hc : 0 ≤ C := (norm_nonneg _).trans (b 1)
  apply integral_all (isClosed_tsupport f).measurableSet
    f.hasCompactSupport'.isCompact.measure_lt_top.ne (weighted_int ν hS _ _)
  · intro g hg
    rw [image_eq_zero_of_notMem_tsupport hg,zero_smul]
  · intro g _
    exact (P.all g mx).smul _
  · intro p _ _
    refine ⟨C * size p x,mul_nonneg hc (positive _ _),fun g _ => ?_⟩
    rw [size_smul,P.size_eq]
    exact mul_le_mul_of_nonneg_right (b _) (positive _ _)

end QINilpotent.PaperI.Transfer
