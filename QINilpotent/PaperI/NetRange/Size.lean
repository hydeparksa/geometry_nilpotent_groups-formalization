module

public import QINilpotent.PaperI.NetRange.Norm

/-! The length allowance absorbs any fixed number of segments with bounded letters. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

variable {V Z ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup Z] [Module ℝ Z] {τ : Triple V Z} (f : Flag.Frame τ ι)
    {r t : ℝ} [Fintype ι] [FiniteDimensional ℝ V]

def Sized (n : ℕ) (w : List V) := w.length ≤ n ∧ ∀ v ∈ w, ‖v‖ ≤ n

omit [FiniteDimensional ℝ V] [NormedSpace ℝ V] in
theorem Sized.cost {n : ℕ} {w : List V} (h : Sized n w) : wordCost w ≤ (n:ℝ)^2 := by
  have aux (v : List V) (hv : ∀ x ∈ v, ‖x‖ ≤ n) : wordCost v ≤ (v.length:ℝ) * n := by
    induction v with
    | nil => simp [wordCost]
    | cons x v ih =>
      rw [wordCost,List.length_cons,Nat.cast_succ,add_mul,one_mul]
      exact add_le_add (ih fun y hy => hv y (List.mem_cons_of_mem _ hy)) (hv x (by simp))
  rw [sq]
  exact (aux w h.2).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h.1) (by positivity))

theorem stretch_fits {κ : ℝ} (hk : 0 < κ) (n : ℕ) :
    ∀ᶠ r : ℝ in atTop, ∀ t : ℝ, 1 ≤ t → t ≤ r^κ →
      ∀ w : List V, Sized n w → Fits n (r^(1+κ)) (w.map (stretch f r t)) := by
  obtain ⟨C,hC,h⟩ := stretch_norm f
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (tendsto_rpow_atTop (half_pos hk)).eventually (eventually_ge_atTop (C * (n:ℝ)^2))]
    with r hr hR t ht htr w hw
  refine ⟨by simpa only [List.length_map] using hw.1,
    (map_cost _ (h r t hr.le ht) w).trans ?_⟩
  have hp := zero_le_one.trans ht
  have he : t^(1/2 : ℝ) ≤ r^(κ/2) := by
    have hh := Real.rpow_le_rpow hp htr (by norm_num : (0 : ℝ) ≤ 1/2)
    rwa [← Real.rpow_mul hr.le,mul_one_div] at hh
  calc
    _ ≤ C * (r * r^(κ/2)) * (n:ℝ)^2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hr.le) hC)
        hw.cost (cost_nonneg w) (by positivity)
    _ = r * (C * (n:ℝ)^2 * r^(κ/2)) := by ring
    _ ≤ r * (r^(κ/2) * r^(κ/2)) := by gcongr
    _ = _ := by rw [← Real.rpow_add hr,add_halves,Real.rpow_add hr,Real.rpow_one]

end QINilpotent.PaperI.Geometry
