module

public import QINilpotent.PaperI.ExamplePacket.Mode

/-! The unperturbed diagonal term is exactly one step of the planar walk. Integration by parts replaces the exterior area by a single scalar product. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Pulse
open Module Set Filter Topology
open Heis Contact Real Metric MeasureTheory Paths Heis.Turn
open Contact.Waves (A smoothA)
open scoped NNReal ENNReal

open Examples.Lattice (Ω)
open scoped RealInnerProductSpace

noncomputable def stride := coefficient * ε^2

theorem stride_neg : stride < 0 := mul_neg_of_neg_of_pos negative (sq_pos_of_pos ε_pos)

namespace Law
variable {P : Schedule} (L : Law P)


theorem area_frozen (i : ℕ) (v : V) (hv : v.2 = 0) :
    (∫ s, area (P.lead i s) (P.frozen i v s) ∂L.μ) =
      2 * stride * P.a i * (mat (P.d i) v).1.1 := by
  have he (s : Ω) : area (P.lead i s) (P.frozen i v s) =
      P.t i ^ 2 * area ((P.block i).value 0 (s i)) ((P.block i).matrix 0 (s i) v).1 := by
    simp [area,Schedule.lead,Schedule.frozen]
    ring
  simp only [he]
  rw [integral_const_mul,Block.area_mean _ (L.uniform i) _ hv]
  change P.t i ^ 2 * (R i * (2 * coefficient * (mat (P.d i) v).1.1)) = _
  rw [stride]
  linear_combination 2 * coefficient * (mat (P.d i) v).1.1 * P.rt₂ i

theorem area_pair (i : ℕ) (v : V) :
    (∫ s, area (P.lead i s) (P.frozen i v s) ∂L.μ) =
      2 * ⟪L.d₀ i π₁,L.p₀ i v π₂⟫ := by
  have a := planeField (P.cont_lead i)
  have b := planeField (P.cont_frozen i v)
  have he : (∫ s, area (P.lead i s) (P.frozen i v s) ∂L.μ) =
      ⟪L.d₀ i π₁,L.p₀ i v π₂⟫ - ⟪L.d₀ i π₂,L.p₀ i v π₁⟫ := by
    rw [scalar_inner (L.d₀_ae _ _) (L.p₀_ae _ _ _),
      scalar_inner (L.d₀_ae _ _) (L.p₀_ae _ _ _),
      ← integral_sub (((a.row π₁).mul (b.row π₂)).integrable _)
        (((a.row π₂).mul (b.row π₁)).integrable _)]
    rfl
  have h := (L.first i v π₁).skew (L.first i v π₂)
  rw [real_inner_comm] at h
  linarith

theorem leading (j i : ℕ) (v : V) (hv : v.2 = 0) :
    ⟪(L.T.cuts j).P (L.d₀ i π₁),L.p₀ i v π₂⟫ =
      if R i^2 ≤ 2*π*Threshold.radius j then
        stride * P.a i * (mat (P.d i) v).1.1 else 0 := by
  rw [L.keep]
  split
  · linarith [L.area_frozen i v hv,L.area_pair i v]
  exact inner_zero_left _

end Law

end QINilpotent.PaperI.Examples.Pulse
