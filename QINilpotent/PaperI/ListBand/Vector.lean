module

public import QINilpotent.PaperI.ListBand.Layer

/-! Finite Euclidean norms as scalar Hilbert vectors. Restriction commutes
with the sum of squares. -/
@[expose] public section
namespace QINilpotent.PaperI.Transfer
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {x y z : Hilbert μ} {u v : ℤ → Hilbert μ} {s : Finset ℤ}

namespace Shape

theorem square_mem (s : Finset ℤ) (u : ℤ → Hilbert μ) : MemLp (square.field s u) 2 μ := by
  refine (memLp_finsetSum s (fun i _ => (Lp.memLp (u i)).norm)).mono
    (square.measurable s u).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  simp only [Real.norm_eq_abs]
  rw [abs_of_nonneg (show 0 ≤ square.field s u ω from square.nonneg _ _),
    abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
  exact square.le_total _ _

noncomputable def vector (s : Finset ℤ) (u : ℤ → Hilbert μ) : Hilbert μ :=
  (square_mem s u).toLp _

theorem vector_ae (s : Finset ℤ) (u : ℤ → Hilbert μ) :
    ⇑(vector s u) =ᵐ[μ] square.field s u := MemLp.coeFn_toLp _

theorem vector_majorises (u : ℤ → Hilbert μ) {j : ℤ} (hj : j ∈ s) :
    |u j| ≤ vector s u := by
  apply (Lp.coeFn_le _ _).mp
  filter_upwards [Lp.coeFn_abs (u j),vector_ae s u] with ω e k
  rw [e,k]
  exact field_le hj u _

theorem vector_moments (h : ∀ i ∈ s, HasMoments μ (u i : Ω → ℝ)) :
    HasMoments μ (vector s u : Ω → ℝ) :=
  (square.moments h).congr (vector_ae s u).symm

theorem vector_event {B : Set Ω} (hB : NullMeasurableSet B μ)
    (s : Finset ℤ) (u : ℤ → Hilbert μ) :
    (∫ ω in B, vector s u ω ^ 2 ∂μ) = ∑ i ∈ s, ‖onEvent hB (u i)‖ ^ 2 := by
  calc
    _ = ∫ ω in B, ∑ i ∈ s, u i ω ^ 2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [(vector_ae s u).filter_mono (ae_mono Measure.restrict_le_self)] with ω e
      rw [e,field,read_sq]
    _ = _ := by
      simp_rw [norm_event_sq]
      exact integral_finsetSum s fun i _ => (Lp.memLp (u i)).integrable_sq.integrableOn

theorem max_square (s : Finset ℤ) (u : ℤ → Hilbert μ) :
    square.maximal s u = square.field s u := funext fun _ => square_trunc _ _

theorem max_square_integral (s : Finset ℤ) (u : ℤ → Hilbert μ) :
    (∫ ω, square.maximal s u ω ^ 2 ∂μ) = ∑ i ∈ s, ‖u i‖ ^ 2 := by
  rw [max_square,square_integral]

end Shape

end QINilpotent.PaperI.Transfer
