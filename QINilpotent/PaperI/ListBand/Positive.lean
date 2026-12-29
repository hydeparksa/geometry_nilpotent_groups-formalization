module

public import QINilpotent.PaperI.ListBand.Restricted

/-! For positive inputs the adjoint estimate controls a sum of averages.
This is the L² step for eq:positive in Paper I §4. -/
@[expose] public section
namespace QINilpotent.PaperI.Transfer
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {x y z : Hilbert μ} {u v : ℤ → Hilbert μ} {s : Finset ℤ}
variable {ρ C M R : ℝ} {d : ℤ}
    {T U A : ℤ → Hilbert μ →L[ℝ] Hilbert μ}

theorem event_abs {B : Set Ω} (hB : NullMeasurableSet B μ) (x : Hilbert μ) :
    |onEvent hB x| = onEvent hB |x| := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_abs (onEvent hB x),event_ae hB x,Lp.coeFn_abs x,event_ae hB |x|]
    with ω a b c e
  rw [a,b,e]
  by_cases h : ω ∈ B <;> simp only [indicator,h,ite_true,ite_false,c,abs_zero]

theorem inner_abs (x y : Hilbert μ) : ⟪x,y⟫ ≤ ⟪|x|,|y|⟫ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_mono_ae (L2.integrable_inner _ _) (L2.integrable_inner _ _)
  filter_upwards [Lp.coeFn_abs x,Lp.coeFn_abs y] with ω a b
  rw [a,b,Real.inner_apply,Real.inner_apply,← abs_mul]
  exact le_abs_self _

theorem scalar_max_positive (h : ∀ i ∈ s, 0 ≤ u i) :
    peak s (fun i => |∑ j ∈ Shape.tail s i, u j|) ≤ ∑ j ∈ s, u j := by
  refine peak_le (Finset.sum_nonneg h) fun i _ => ?_
  have sub : Shape.tail s i ⊆ s := Finset.filter_subset _ _
  rw [abs_of_nonneg (Finset.sum_nonneg (fun j hj => h j (sub hj)))]
  exact Finset.sum_le_sum_of_subset_of_nonneg sub fun j hj _ => h j hj

theorem Restricted.positive (h : Averages A M C d) (hu : ∀ i ∈ s, 0 ≤ u i) :
    Restricted Shape.scalar s A u (∑ i ∈ s, u i) (2*C) := by
  intro B hB
  have n (i : ℤ) (hi : i ∈ s) := event_nonneg hB (hu i hi)
  have he := h.dual n
  have hn := scalar_max_positive (fun i hi => h.pos i (n i hi))
  rw [Shape.scalar_max_integral,← norm_event_sq hB,map_sum,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_mono (peak_nonneg _ _) hn).trans he) _

def headSet (s : Finset ℤ) (i : ℤ) := s.filter (· ≤ i)

theorem prefix_majorise (s : Finset ℤ) (u : ℤ → Hilbert μ) (i : ℤ) :
    |∑ j ∈ headSet s i, u j| ≤ ∑ j ∈ s, |u j| := by
  have e : |∑ j ∈ headSet s i, u j| ≤ ∑ j ∈ headSet s i, |u j| := by
    refine sup_le (Finset.sum_le_sum fun j _ => le_abs_self _) ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun j _ => neg_le_abs _
  apply e.trans
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun _ _ _ => abs_nonneg _)

end QINilpotent.PaperI.Transfer
