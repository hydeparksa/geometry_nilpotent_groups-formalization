module

public import QINilpotent.PaperI.ExampleCascade.Profile

/-! A central half-turn at one scale fixes all earlier coordinates. This is the reason for choosing a geometric ratio equal to four. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Pulse
open Module Set Filter Topology
open Heis Contact Real Metric MeasureTheory Paths Heis.Turn
open Contact.Waves (A smoothA)
open scoped NNReal ENNReal

open Examples.Lattice (Ω)

noncomputable def half (i : ℕ) := e.exp ((R i^2/2) • Z)

theorem half_central (i : ℕ) (g : H) : Commute g (half i) := Heis.central _ _

theorem old {i k : ℕ} (h : i < k) : ∃ n : ℤ, (R i)⁻¹^2 * (R k^2 / 2) = n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  refine ⟨8 * 16^m,?_⟩
  push_cast
  change ((4:ℝ)^i)⁻¹^2 * ((4^((i+1)+m))^2/2) = _
  rw [pow_add,pow_succ _ i,show (16:ℝ)^m = (4^m)^2 by
    rw [← pow_mul,mul_comm,pow_mul]; norm_num]
  field_simp
  ring

theorem central_period (s : Lattice.Space) (n : ℤ) :
    Lattice.shift s (e.exp ((n:ℝ) • Z)) = s := by
  rw [Lattice.shift_rep,(Heis.central _ _).eq,Lattice.invariant, Lattice.proj_rep]
  rw [expZ]
  exact ⟨⟨0,by simp⟩,⟨0,by simp⟩,⟨n,rfl⟩⟩

namespace Schedule
variable (P : Schedule)


theorem old_coordinate {i k : ℕ} (h : i < k) (s : Ω) : P.act (half k) s i = s i := by
  obtain ⟨n,he⟩ := old h
  rw [P.act_apply,Block.act,half,Block.centre]
  change Lattice.shift _ (e.exp (((R i)⁻¹^2 * (R k^2/2)) • Z)) = _
  rw [he,central_period]

theorem current_coordinate (i : ℕ) (s : Ω) :
    P.act (half i) s i = Lattice.shift (s i) (e.exp ((1/2:ℝ) • Z)) := by
  rw [P.act_apply,Block.act,half,Block.centre]
  have h : (P.block i).r⁻¹^2 * (R i^2 / 2) = 1/2 := by
    change (R i)⁻¹^2 * (R i^2 / 2) = 1/2
    have := pos i
    field_simp
  rw [h]

theorem old_b {i k : ℕ} (h : i ≤ k) (s : Ω) : P.b (P.act (half k) s) i = P.b s i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [P.next,P.next,whereAt,whereAt,ih (Nat.le_of_succ_le h),P.old_coordinate h]

theorem old_point {i k : ℕ} (h : i < k) (s : Ω) :
    P.whereAt (P.act (half k) s) i = P.whereAt s i := by
  rw [whereAt,whereAt,P.old_coordinate h,P.old_b h.le]

theorem old_frame {i k : ℕ} (h : i ≤ k) (s : Ω) :
    P.J (P.act (half k) s) i 1 = P.J s i 1 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [P.step_J,P.step_J,P.change,P.change,P.old_point h,ih (Nat.le_of_succ_le h)]

theorem old_packet {i k : ℕ} (h : i < k) (s : Ω) :
    P.packet i (P.act (half k) s) = P.packet i s := by rw [packet,packet,P.old_point h]

theorem new_point (i : ℕ) (s : Ω) :
    P.whereAt (P.act (half i) s) i =
      Lattice.shift (P.whereAt s i) (e.exp ((1/2:ℝ) • Z)) := by
  rw [whereAt,whereAt,P.current_coordinate,P.old_b le_rfl,Block.act,Block.act,
    ← Lattice.shift_mul,← Lattice.shift_mul,(Heis.central _ _).eq]

end Schedule

end QINilpotent.PaperI.Examples.Pulse
