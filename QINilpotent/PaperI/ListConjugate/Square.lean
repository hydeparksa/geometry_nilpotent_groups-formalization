module

public import QINilpotent.PaperI.ListConjugate.Holder

/-! A vector norming field for a finite set of scales. Its pointwise square length never exceeds the scalar field. -/
@[expose] public section
namespace QINilpotent.PaperI.Transfer
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Measure PaperII
open scoped CompactlySupported

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → ℝ} {x y z : Hilbert μ} {u v : ℤ → Hilbert μ} {s : Finset ℤ}
    {p q : ℝ≥0∞} {C : ℝ} (h : p.toReal.HolderConjugate q.toReal)

theorem square_nonneg (s : Finset ℤ) (u : ℤ → Hilbert μ) (ω : Ω) :
    0 ≤ Shape.square.field s u ω := Real.sqrt_nonneg _

theorem scalar_inner_sum (s : Finset ℤ) (u v : ℤ → Hilbert μ) :
    ∑ i ∈ s, ⟪v i,u i⟫ = ∫ ω, ∑ i ∈ s, u i ω * v i ω ∂μ := by
  simp_rw [L2.inner_def]
  exact (integral_finsetSum s fun i _ => L2.integrable_inner (v i) (u i)).symm

theorem norming_square (s : Finset ℤ) (u : ℤ → Hilbert μ)
    (mz : HasMoments μ (z : Ω → ℝ)) (ht : p ≠ ∞) :
    ∃ v : ℤ → Hilbert μ, (∀ i ∈ s, HasMoments μ (v i : Ω → ℝ)) ∧
      lpNorm (Shape.square.field s v) p μ ≤ lpNorm z p μ ∧
      (∫ ω, Shape.square.field s u ω * z ω ∂μ) = ∑ i ∈ s, ⟪v i,u i⟫ := by
  let F := Shape.square.field s u
  let Y (i : ℤ) (ω : Ω) := if i ∈ s then u i ω / F ω * z ω else 0
  have b (i : ℤ) (ω : Ω) : |Y i ω| ≤ |z ω| := by
    by_cases h : i ∈ s
    · simp only [Y,h,ite_true,abs_mul,abs_div]
      exact mul_le_of_le_one_left (abs_nonneg _) (div_le_one_of_le₀
        ((Shape.field_le h u ω).trans (le_abs_self _)) (abs_nonneg _))
    · simp [Y,h]
  have m (i : ℤ) : HasMoments μ (Y i) := by
    have e : Measurable (Y i) := by
      by_cases h : i ∈ s
      · simp only [Y,h,ite_true]
        exact ((Lp.stronglyMeasurable _).measurable.div
          (Shape.square.measurable s u)).mul (Lp.stronglyMeasurable _).measurable
      · simpa only [Y,h,ite_false] using (measurable_const : Measurable (fun _ : Ω => (0:ℝ)))
    exact fun r hr => (mz r hr).mono e.aestronglyMeasurable (ae_of_all _ (b i))
  let v (i : ℤ) := asVector (m i)
  have mv (i : ℤ) := asVector_all (m i)
  have ev : ∀ᵐ ω ∂μ, ∀ i, v i ω = Y i ω := ae_all_iff.mpr fun i => asVector_ae (m i)
  have E (ω : Ω) : ∑ i ∈ s, u i ω ^ 2 = F ω ^ 2 := (Shape.read_sq _ _).symm
  refine ⟨v,fun i _ => mv i,lp_le_ae (Shape.square.measurable s v).aestronglyMeasurable
    (mz _ ht) ?_,?_⟩
  · filter_upwards [ev] with ω ho
    rw [← sq_le_sq₀ (abs_nonneg _) (abs_nonneg _),sq_abs,sq_abs,Shape.field,Shape.read_sq]
    calc
      _ = ∑ i ∈ s, ((u i ω)^2 / (F ω)^2) * (z ω)^2 := Finset.sum_congr rfl fun i hi => by
        simp only [ho,Y,hi,ite_true,mul_pow,div_pow]
      _ ≤ _ := by
        rw [← Finset.sum_mul,← Finset.sum_div,E]
        exact mul_le_of_le_one_left (sq_nonneg _) (div_self_le_one _)
  · rw [scalar_inner_sum]
    refine integral_congr_ae ?_
    filter_upwards [ev] with ω ho
    change F ω * z ω = _
    symm
    calc
      _ = ∑ i ∈ s, ((u i ω)^2 / F ω) * z ω := Finset.sum_congr rfl fun i hi => by
        simp only [ho,Y,hi,ite_true,← mul_assoc,← mul_div_assoc,sq]
      _ = _ := by
        rw [← Finset.sum_mul,← Finset.sum_div,E]
        by_cases f : F ω = 0
        · simp [f]
        rw [sq,mul_div_cancel_right₀ _ f]

end QINilpotent.PaperI.Transfer
