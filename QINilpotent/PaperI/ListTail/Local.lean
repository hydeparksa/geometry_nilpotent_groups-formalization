module

public import QINilpotent.PaperI.ListTail.Fields

/-! A maximal L² bound for restricted inputs passes to a local estimate
for either shape of the output. -/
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

theorem local_of_cut [IsProbabilityMeasure μ] {X Y : Ω → ℝ} {C : ℝ}
    (cut : ∀ t : ℝ, 0 ≤ t → ∃ v : ℤ → Hilbert μ,
      (∀ i ∈ s, HasMoments μ (v i : Ω → ℝ)) ∧
      (∀ i ∈ s, ∀ᵐ ω ∂μ, t < q.field (tail s i) u ω → u i ω = v i ω) ∧
      (∫ ω, q.maximal s v ω ^ 2 ∂μ) ≤
        C ^ 2 * ∫ ω in {ω | t < q.maximal s u ω + Y ω}, X ω ^ 2 ∂μ) :
    Local μ (2*C) (q.maximal s u) X Y := by
  intro t ht
  obtain ⟨v,m,e,b⟩ := cut t ht
  rw [mul_pow,mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left b (sq_nonneg _))
  rw [← integral_const_mul]
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
    ((q.maximal_moments m).sq.integrable.const_mul _)
  filter_upwards [ae_ball_iff (S := (↑s : Set ℤ)) s.countable_toSet |>.mpr e] with ω ho
  have hh := q.stopping s (fun j => u j ω) (fun j => v j ω) ht ho
  exact (pow_le_pow_left₀ (le_max_right _ _) hh 2).trans (mul_pow _ _ 2).le

theorem scalar_eq (s : Finset ℤ) (u : ℤ → Hilbert μ) :
    ⇑|∑ i ∈ s, u i| =ᵐ[μ] scalar.field s u := by
  filter_upwards [Lp.coeFn_abs (∑ i ∈ s, u i),Lp.coeFn_fun_finsetSum s u] with ω e k
  rw [e,k]
  rfl

theorem scalar_max_eq (s : Finset ℤ) (u : ℤ → Hilbert μ) :
    ⇑(peak s (fun i => |∑ j ∈ tail s i, u j|)) =ᵐ[μ] scalar.maximal s u := by
  filter_upwards [peak_ae s (fun i => |∑ j ∈ tail s i, u j|),
    ae_all_iff.mpr (fun i => scalar_eq (tail s i) u)] with ω e k
  rw [e]
  exact congrArg (peak s) (funext k)

theorem scalar_max_integral (s : Finset ℤ) (u : ℤ → Hilbert μ) :
    (∫ ω, scalar.maximal s u ω ^ 2 ∂μ) = ‖peak s (fun i => |∑ j ∈ tail s i, u j|)‖ ^ 2 := by
  rw [norm_sq_eq]
  exact integral_congr_ae ((scalar_max_eq s u).symm.mono fun _ eq => congrArg (· ^ 2) eq)

end Shape

end QINilpotent.PaperI.Transfer
