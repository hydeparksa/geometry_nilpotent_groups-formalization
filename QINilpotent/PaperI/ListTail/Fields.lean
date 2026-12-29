module

public import QINilpotent.PaperI.ListTail.Change

/-! Finite square functions and maximal partial sums of fields. -/
@[expose] public section
namespace QINilpotent.PaperI.Transfer
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {x y z : Hilbert μ} {u v : ℤ → Hilbert μ} {s : Finset ℤ}

namespace Shape

variable (q : Shape)

noncomputable def field (q : Shape) (s : Finset ℤ) (u : ℤ → Hilbert μ) (ω : Ω) :=
  q.read s (fun i => u i ω)

noncomputable def maximal (q : Shape) (s : Finset ℤ) (u : ℤ → Hilbert μ) (ω : Ω) :=
  q.trunc s (fun i => u i ω)

theorem measurable (s : Finset ℤ) (u : ℤ → Hilbert μ) : Measurable (q.field s u) := by
  cases q with
  | scalar =>
    exact (show Measurable (fun ω => ∑ i ∈ s, u i ω) from Finset.measurable_fun_sum _
      fun i _ => (Lp.stronglyMeasurable (u i)).measurable).norm
  | square =>
    exact Real.continuous_sqrt.measurable.comp
      (show Measurable (fun ω => ∑ i ∈ s, u i ω ^ 2) from Finset.measurable_fun_sum _
        fun i _ => (Lp.stronglyMeasurable (u i)).measurable.pow_const 2)

theorem moments (h : ∀ i ∈ s, HasMoments μ (u i : Ω → ℝ)) :
    HasMoments μ (q.field s u) := by
  intro p ht
  have b := HasMoments.sum s (fun i hi => (h i hi).abs)
  apply (b p ht).mono (q.measurable s u).aestronglyMeasurable
  refine Eventually.of_forall fun ω => ?_
  rw [field,Real.norm_of_nonneg (q.nonneg s (fun i => u i ω)),
    Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg (u i ω))]
  exact q.le_total s _

theorem maximal_measurable (s : Finset ℤ) (u : ℤ → Hilbert μ) :
    Measurable (q.maximal s u) :=
  peak_measurable (w := fun i => q.field (tail s i) u) (fun _ _ => q.measurable _ _)

theorem maximal_moments (h : ∀ i ∈ s, HasMoments μ (u i : Ω → ℝ)) :
    HasMoments μ (q.maximal s u) :=
  peak_moments (w := fun i => q.field (tail s i) u)
    (fun _ _ => q.moments fun j hj => h j (Finset.mem_filter.mp hj).1)

theorem square_integral (s : Finset ℤ) (u : ℤ → Hilbert μ) :
    (∫ ω, square.field s u ω ^ 2 ∂μ) = ∑ i ∈ s, ‖u i‖ ^ 2 := by
  simp_rw [field,read_sq,norm_sq_eq]
  exact integral_finsetSum s fun i _ => (Lp.memLp (u i)).integrable_sq

theorem field_le {i : ℤ} (hi : i ∈ s) (u : ℤ → Hilbert μ) (ω : Ω) :
    |u i ω| ≤ square.field s u ω := by
  rw [field,← sq_le_sq₀ (abs_nonneg _) (square.nonneg s (fun i => u i ω)),sq_abs,read_sq]
  exact Finset.single_le_sum (fun j _ => sq_nonneg (u j ω)) hi

end Shape

end QINilpotent.PaperI.Transfer
