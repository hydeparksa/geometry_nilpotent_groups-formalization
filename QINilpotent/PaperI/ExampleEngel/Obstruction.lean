module

public import QINilpotent.PaperI.ExampleEngel.Scale

/-! The two values forced on the centre by a lift of the first block. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Engel
open Module Set Filter Topology
open scoped ContDiff
open Heis (Plane area)

open Scaling

theorem obstruction (r : ℝ) (F : L → L)
    (lie : ∀ v w, F (e.ad v w) = e.ad (F v) (F w))
    (first : ∀ v, F v - scale r v ∈ series C 1) : r^2 = 1 := by
  have eq (v : L) : (F v).1 = (v.1.1,r • v.1.2) := by
    have h := first v
    rw [series_second,mem_second,Prod.fst_sub,sub_eq_zero] at h
    exact h
  have h₁ : F Z = Z := by
    rw [← XW,lie,← XY,lie,ad,ad]
    ext <;> simp [ad,bracket,eq,X,Y,area]
  have h₂ : F Z = r^2 • Z := by
    rw [← AB,lie,ad,ad]
    ext <;> simp [bracket,eq,A,B,area]; ring
  have h := congrArg (fun v : L => v.2.2) (h₂.symm.trans h₁)
  simpa [Z] using h

theorem no_lift (r : ℝ) (hr : r^2 ≠ 1) :
    ¬ ∃ F : L →ₗ[ℝ] L, (∀ v w, F (e.ad v w) = e.ad (F v) (F w)) ∧
      ∀ v, F v - scale r v ∈ series C 1 := by
  rintro ⟨F,h,k⟩
  exact hr (obstruction r F h k)

end QINilpotent.PaperI.Examples.Engel
