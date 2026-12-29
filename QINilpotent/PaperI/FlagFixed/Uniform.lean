module

public import QINilpotent.PaperI.FlagFixed.Response

/-! Uniform bounds from the trial values to the response and then to every jump. -/
@[expose] public section
namespace QINilpotent.PaperI.Flag
open Module Set
open Filter Topology Metric MeasureTheory Measure PaperII.Degree
open scoped ContDiff

variable {V Z : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup Z] [Module ℝ Z] 

namespace Trial
variable (t : Triple V Z) {θ : ℝ} {u v : Trial V} {r : ℝ}

theorem cost_bound (pos : 0 < θ) (nr : 0 ≤ r)
    (b : ∀ x, |u.a x - v.a x| ≤ r) (x : V) :
    u.cost t θ x ≤ v.cost t θ x + θ * (r + r) := by
  apply u.cost_le t θ (add_nonneg (v.cost_nonneg _ _ _) (by positivity))
  intro y z n
  apply le_trans _ (add_le_add_left (v.le_cost t θ n) _)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (b y)).2,(abs_le.mp (b z)).2]) pos.le

theorem response_bound (pos : 0 < θ) (nr : 0 ≤ r)
    (b : ∀ x, |u.a x - v.a x| ≤ r) (x : V) :
    |(u.response t θ).val x - (v.response t θ).val x| ≤ θ * (r + r) := by
  have a := cost_bound t pos nr b x
  have c := cost_bound t pos nr (u := v) (v := u) (fun y => by rw [abs_sub_comm]; exact b y) x
  exact (abs_max_sub_max_le_max _ _ _ _).trans
    (max_le (by rw [sub_self,abs_zero]; positivity) (abs_le.mpr ⟨by linarith, by linarith⟩))

end Trial
namespace Height
variable {b c : Height V} {r : ℝ} (S : Submodule ℝ V)

theorem jump_ineq (nr : 0 ≤ r) (h : ∀ x, |b.val x - c.val x| ≤ r) :
    b.jump S - c.jump S ≤ r+r := by
  obtain ⟨x,m,e⟩ := c.inner_eq S
  have i : b.inner S ≤ c.inner S + r := by
    linarith [b.inner_le S m,(abs_le.mp (h x)).2]
  have o : c.outer S ≤ b.outer S + r := by
    rcases c.outer_eq S with z | ⟨y,n,f⟩
    · linarith [b.outer_nonneg S]
    · linarith [b.le_outer S n,(abs_le.mp (h y)).1]
  rw [sub_le_iff_le_add,jump,jump]
  exact max_le (by linarith [le_max_left 0 (c.inner S - c.outer S)])
    (by linarith [le_max_right 0 (c.inner S - c.outer S)])

theorem jump_bound (nr : 0 ≤ r) (h : ∀ x, |b.val x - c.val x| ≤ r) :
    |b.jump S - c.jump S| ≤ r+r :=
  abs_sub_le_iff.mpr ⟨jump_ineq S nr h,jump_ineq S nr (fun x => by rw [abs_sub_comm]; exact h x)⟩

end Height

end QINilpotent.PaperI.Flag
