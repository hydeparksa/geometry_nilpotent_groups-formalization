module

public import QINilpotent.PaperII.Shared.Curves

/-! Paper II §2. Use positive dilations. To avoid a dependent index, the
values of δ at non-positive arguments are left unspecified. -/
@[expose] public section
namespace QINilpotent.PaperII
open Metric NNReal

structure Dilations (G : Type*) [Group G] [MetricSpace G] where
  δ : ℝ → G ≃* G
  scale : ∀ {r : ℝ}, 0 < r → ∀ x y, dist (δ r x) (δ r y) = r * dist x y

structure Lines {G : Type*} [Group G] [MetricSpace G] (D : Dilations G) (ι : Type*) where
  line : ι → ℝ → G
  add : ∀ i s t, line i (s+t) = line i s * line i t
  dilate : ∀ {r : ℝ}, 0 < r → ∀ i t, D.δ r (line i t) = line i (r*t)

namespace Lines
variable {G ι : Type*} [Group G] [MetricSpace G] {D : Dilations G} (E : Lines D ι)

def generators : Set G := {g | ∃ i t, E.line i t = g}

theorem zero (i : ι) : E.line i 0 = 1 := by
  apply mul_left_cancel (a := E.line i 0)
  rw [← E.add, add_zero, mul_one]

theorem scale_mem {x : G} (hx : x ∈ E.generators) {r : ℝ} (hr : 0 < r) :
    D.δ r x ∈ E.generators := by
  obtain ⟨i,t,rfl⟩ := hx
  exact ⟨i,r*t,(E.dilate hr i t).symm⟩

variable [IsIsometricSMul G G]

theorem dist_of_lt (i : ι) {s t : ℝ} (h : s < t) :
    dist (E.line i s) (E.line i t) = dist 1 (E.line i 1) * dist s t := by
  have hd := D.scale (sub_pos.mpr h) 1 (E.line i 1)
  rw [map_one, E.dilate (sub_pos.mpr h), mul_one] at hd
  calc
    _ = dist (E.line i s * 1) (E.line i s * E.line i (t-s)) := by
      rw [mul_one, ← E.add, add_sub_cancel]
    _ = _ := by rw [dist_mul_left, hd, dist_comm s t, Real.dist_eq, abs_of_pos (sub_pos.mpr h),
                   mul_comm]

theorem lip (i : ι) : LipschitzWith (nnDist 1 (E.line i 1)) (E.line i) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  change dist (E.line i s) (E.line i t) ≤ dist 1 (E.line i 1) * dist s t
  rcases lt_trichotomy s t with h|rfl|h
  · exact (E.dist_of_lt i h).le
  · simp
  · rw [dist_comm, dist_comm s, E.dist_of_lt i h]

end Lines
end QINilpotent.PaperII
