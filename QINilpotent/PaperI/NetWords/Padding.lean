module

public import QINilpotent.PaperI.NetWords.Theorem

/-! A fixed number of coordinates suffices for all words up to that length. Padding by zero adds only constant arcs. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c) [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
    [IsIsometricSMul G G]

noncomputable def pad (n : ℕ) (w : List V) (j : Fin n) : V := w.getD j.val 0

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
theorem pad_norm (n : ℕ) (w : List V) : ‖pad n w‖ ≤ wordCost w := by
  apply (pi_norm_le_iff_of_nonneg (cost_nonneg w)).mpr
  intro j
  suffices ∀ m : ℕ, ‖w.getD m 0‖ ≤ wordCost w from this j.val
  induction w with
  | nil => simp [wordCost]
  | cons v w ih =>
    rintro (_|m)
    · rw [List.getD_cons_zero,wordCost]
      exact le_add_of_nonneg_left (cost_nonneg w)
    · rw [List.getD_cons_succ,wordCost]
      exact (ih m).trans (le_add_of_nonneg_right (norm_nonneg _))

include H

theorem zero_arc (x : G) (f : G → V) :
    arc H (f ∘ path H.horizontal x 0) 1 = 1 := by
  have eq : f ∘ path H.horizontal x 0 = fun _ => f x := by
    funext t
    simp [path,Horizontal.lift,e.zero]
  rw [eq]
  have h : LipschitzWith 0 (fun _ : ℝ => f x) := LipschitzWith.of_dist_le_mul fun _ _ => by simp
  obtain ⟨C,c⟩ := lift_bound H.horizontal
  have hd := (arc_bound H h c).dist_le_mul 1 0
  rw [(arc_spec H h).1,mul_zero,NNReal.coe_zero,zero_mul] at hd
  exact dist_le_zero.mp hd

theorem pad_eq (f : G → V) (n : ℕ) (w : List V) (h : w.length ≤ n) :
    wordPoint H (List.ofFn (pad n w)) = wordPoint H w ∧
    travel H f (List.ofFn (pad n w)) = travel H f w := by
  induction n generalizing w with
  | zero =>
    have : w = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
    simp [this]
  | succ n ih =>
    cases w with
    | nil =>
      obtain ⟨a,b⟩ := ih [] (Nat.zero_le _)
      rw [List.ofFn_succ,show (fun j : Fin n => pad (n+1) [] j.succ) = pad n [] by ext; simp [pad],
        show pad (n+1) ([] : List V) 0 = 0 by simp [pad]]
      simp only [wordPoint,travel,a,b,zero_arc,Horizontal.lift,map_zero,e.zero,mul_one,and_self]
    | cons v w =>
      obtain ⟨a,b⟩ := ih w (Nat.le_of_succ_le_succ h)
      have ht : (fun j : Fin n => pad (n+1) (v::w) j.succ) = pad n w := by
        funext j
        simp [pad]
      rw [List.ofFn_succ,ht,show pad (n+1) (v::w) 0 = v by simp [pad]]
      simp only [wordPoint,travel,a,b,and_self]

end QINilpotent.PaperI.Geometry
