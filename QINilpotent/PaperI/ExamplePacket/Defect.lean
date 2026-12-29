module

public import QINilpotent.PaperI.ExamplePacket.Cross
public import QINilpotent.PaperI.ExamplePacket.Area

/-! Expanding the finite cut areas by successive differences. Moving the derivative by parts groups the four error terms under a common summable majorant. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Pulse
open Module Set Filter Topology
open Heis Contact Real Metric MeasureTheory Paths Heis.Turn
open Contact.Waves (A smoothA)
open scoped NNReal ENNReal

open Examples.Lattice (Ω)
open Cuts Mark
open scoped RealInnerProductSpace

namespace Law
variable {P : Schedule} (L : Law P)


noncomputable def defect (M : Space L.T.S) (v : V) (i : ℕ) :=
  ⟪M.P (L.total i π₁),L.p i v π₂⟫ - ⟪M.P (L.total i π₂),L.p i v π₁⟫ +
  (⟪M.P (L.d i π₁ - L.d₀ i π₁),L.p i v π₂⟫ -
   ⟪M.P (L.d i π₂ - L.d₀ i π₂),L.p₀ i v π₁⟫)

theorem skew (M : Space L.T.S) {v : V} {x x' y y' : Hilbert L.μ}
    (a : L.T.S.HasD e v x x') (b : L.T.S.HasD e v y y') :
    ⟪M.P x,y'⟫ = -⟪M.P y,x'⟫ := by
  rw [← neg_eq_iff_eq_neg,← (a.proj M).skew b,M.symm,real_inner_comm]

theorem finite (M : Space L.T.S) (v : V) (n : ℕ) :
    ⟪M.P (L.total n π₁),L.sum n v π₂⟫ =
      (∑ i ∈ Finset.range n, ⟪M.P (L.d₀ i π₁),L.p₀ i v π₂⟫) +
      ∑ i ∈ Finset.range n, L.defect M v i := by
  induction n with
  | zero => simp [total,sum]
  | succ n ih =>
    rw [show L.total (n+1) π₁ = L.total n π₁ + L.d n π₁ from Finset.sum_range_succ _ _,
      show L.sum (n+1) v π₂ = L.sum n v π₂ + L.p n v π₂ from Finset.sum_range_succ _ _,
      map_add,inner_add_left,inner_add_right,inner_add_right,ih,Finset.sum_range_succ,
      Finset.sum_range_succ,defect,map_sub,map_sub,inner_sub_left,inner_sub_left,
      L.skew M (L.actual n v π₁) (L.total_diff n v π₂),
      L.skew M (L.first n v π₁) (L.actual n v π₂),
      L.skew M (L.first n v π₁) (L.first n v π₂)]
    ring

theorem domination (v : V) :
    ∃ B : ℝ, ∀ M i, |L.defect M v i| ≤ B * P.t i := by
  obtain ⟨C,b⟩ := bounds
  obtain ⟨K,hK,h⟩ := P.uniform_J
  refine ⟨(C^2*K*‖v‖ + C^2*K*‖v‖) + ((C+D.B*(C+C^2))*(D.B*K*‖v‖) +
    (C+D.B*(C+C^2))*(D.B*‖v‖)),fun M i => ?_⟩
  rw [defect,add_mul,add_mul,add_mul]
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_sub _ _).trans (add_le_add (L.cross b hK h row₁ row₂ M i v) (L.cross b hK h row₂ row₁ M i v)))
    ((abs_sub _ _).trans (add_le_add (L.adjust b hK h row₁ row₂ M i v) (L.adjust₀ b row₂ row₁ M i v))))

end Law

end QINilpotent.PaperI.Examples.Pulse
