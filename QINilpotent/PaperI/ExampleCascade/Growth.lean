module

public import QINilpotent.PaperI.ExampleCascade.Amplitude
public import QINilpotent.PaperI.ThresholdContact.Power

/-! A summable majorant for the displacement differences passes directly to the based cocycle. This gives pointwise control, uniformly in the initial sample. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Pulse
open Module Set Filter Topology
open Heis Contact Real Metric MeasureTheory Paths Heis.Turn
open Contact.Waves (A smoothA)
open scoped NNReal ENNReal

open Examples.Lattice (Ω)

noncomputable def xy (g : H) : Plane := (g.x,g.y)

theorem xy_mul (x y : H) : xy (x*y) = xy x + xy y := rfl
theorem xy_inv (x : H) : xy x⁻¹ = -xy x := rfl

namespace Schedule
variable (P : Schedule)


theorem xy_b (s : Ω) (n : ℕ) :
    xy (P.b s n) = ∑ i ∈ Finset.range n, P.packet i s := by
  induction n with
  | zero =>
    rw [Finset.range_zero,Finset.sum_empty]
    rfl
  | succ i h =>
    rw [P.next,xy_mul,h,Finset.sum_range_succ]
    exact congrArg (_ + ·) ((P.block i).proj (P.whereAt s i))

theorem xy_u (s : Ω) (n : ℕ) (g : H) :
    xy (P.u s n g) - xy g =
      ∑ i ∈ Finset.range n, (P.packet i (P.act g s) - P.packet i s) := by
  rw [u,xy_mul,xy_inv,xy_mul,P.xy_b,P.xy_b,Finset.sum_sub_distrib]
  abel

def Growth (w : ℝ → ℝ) :=
  ∃ K : ℝ, 0 < K ∧ ∀ r : ℝ, 1 ≤ r →
    Summable (fun i => √(P.a i / R i) * min (R i) r) ∧
    ∑' i, √(P.a i / R i) * min (R i) r ≤ K * min (w r) (√r)

end Schedule

namespace Law
variable {P : Schedule} (L : Law P)


def Control (w : ℝ → ℝ) :=
  ∃ K : ℝ, 0 < K ∧ ∀ r : ℝ, 1 ≤ r →
    ∀ g, length e g ≤ r → ∀ s, ‖Threshold.error O e L.family.F L.family.θ g s‖ ≤
      K * min (w r) (√r)

theorem control {w : ℝ → ℝ} (h : P.Growth w) : L.Control w := by
  obtain ⟨C,b⟩ := bounds
  obtain ⟨K,hK,k⟩ := h
  let c := max (2*C) (D.B * P.K) * ε
  have hc : 0 < c := mul_pos
    ((mul_pos two_pos b.pos).trans_le (le_max_left _ _)) ε_pos
  refine ⟨c*K,mul_pos hc hK,fun r hr g hg s => ?_⟩
  rw [Threshold.error,L.identity]
  have hl : Tendsto (fun n => xy (P.u s n g) - xy g) atTop (𝓝 (xy (L.family.u s g) - xy g)) :=
    (((show Continuous xy from H.continuous_x.prodMk H.continuous_y).tendsto _).comp
      (P.seq.point s g)).sub_const _
  refine le_of_tendsto hl.norm (Eventually.of_forall fun n => ?_)
  rw [P.xy_u]
  obtain ⟨hs,hb⟩ := k r hr
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
    (fun i _ => P.variation b i s hr hg)).trans ?_)
  have he (i) : max (2*C) (D.B*P.K) * P.t i * min (R i) r =
      c * (√(P.a i / R i) * min (R i) r) := by unfold c Schedule.t; ring
  simp only [he,← Finset.mul_sum]
  rw [mul_assoc c K]
  refine mul_le_mul_of_nonneg_left ?_ hc.le
  exact (hs.sum_le_tsum _ (fun i _ => mul_nonneg (Real.sqrt_nonneg _)
    (le_min (pos i).le (zero_le_one.trans hr)))).trans hb

theorem strict {w : ℝ → ℝ} (h : L.Control w) : Threshold.Contact.Strict L.family.F L.family.θ := by
  obtain ⟨K,hK,b⟩ := h
  refine ⟨K,hK,1/2,by norm_num,by norm_num,fun r hr g hg => ae_of_all _ fun s => ?_⟩
  rw [← Real.sqrt_eq_rpow]
  exact (b _ hr _ hg _).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hK.le)

end Law

end QINilpotent.PaperI.Examples.Pulse
