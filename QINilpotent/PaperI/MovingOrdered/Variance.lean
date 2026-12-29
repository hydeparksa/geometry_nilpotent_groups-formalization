module

public import QINilpotent.PaperI.MovingOrdered.Definition

/-! The one-letter identity gives the mean. The two-letter case for repeated entries forces strict triangularity of the error modulo the common kernel. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric Measure
open scoped NNReal

variable {V Z ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup Z] [Module ℝ Z] {τ : Triple V Z} (f : Flag.Frame τ ι)
    {K : Type*} [MeasurableSpace K] (σ : Measure K) (A : K → Module.End ℝ V)

variable {f σ A} [TopologicalSpace K] [CompactSpace K] [BorelSpace K]
    [IsProbabilityMeasure σ] [FiniteDimensional ℝ V]
    (h : OrderMoments f σ A) (c : ∀ x, Continuous (fun k => A k x))

theorem variance {u : K → ℝ} (hu : Continuous u) {a : ℝ} (first : (∫ k, u k ∂σ) = a)
    (second : (∫ k, u k * u k ∂σ) = a * a) : ∀ᵐ k ∂σ, u k = a := by
  let v (k : K) := (u k - a)^2
  have int {f : K → ℝ} (hf : Continuous f) : Integrable f σ :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he : (∫ k, v k ∂σ) = 0 := by
    have eq (k : K) : v k = u k * u k - 2*a * u k + a*a := by unfold v; ring
    simp_rw [eq]
    have sq : Integrable (fun k => u k * u k) σ := int (hu.mul hu)
    have mix : Integrable (fun k => u k * u k - 2*a * u k) σ := sq.sub ((int hu).const_mul _)
    rw [integral_add mix (integrable_const _),
      integral_sub sq ((int hu).const_mul (2*a)),integral_const_mul,
      second,first,integral_const,probReal_univ,one_smul]
    ring
  have hv := (integral_eq_zero_iff_of_nonneg (f := v) (fun _ => sq_nonneg _)
    (int ((hu.sub continuous_const).pow 2))).mp he
  exact hv.mono fun k hk => sub_eq_zero.mp (sq_eq_zero_iff.mp hk)

include h

omit [TopologicalSpace K] [CompactSpace K] [BorelSpace K] [IsProbabilityMeasure σ]
    [FiniteDimensional ℝ V] in
theorem OrderMoments.one (j : ι) (p : Dual ℝ V) :
    (∫ k, p (A k (f.e j)) ∂σ) = p (f.e j) := by
  simpa only [Fin.prod_univ_one] using h (l := 1) (fun _ => j) (fun _ => p)
    (fun _ _ hij => by omega)

include c in
theorem OrderMoments.triangular [Fintype ι] : ∀ᵐ k ∂σ, Triangular f (A k) := by
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
  by_cases le : f.w i ≤ f.w j
  · have sec := h (l := 2) (fun _ => j) (fun _ => row f i) (fun _ _ _ => ⟨i,rfl,le⟩)
    simp only [Fin.prod_univ_two] at sec
    have v := variance ((row f i).continuous_of_finiteDimensional.comp (c (f.e j)))
      (h.one j (row f i)) sec
    exact v.mono fun k hk _ => hk
  · exact ae_of_all _ fun _ l => (le l).elim

end QINilpotent.PaperI.Moving
