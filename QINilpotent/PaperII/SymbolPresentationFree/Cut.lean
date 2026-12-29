module

public import QINilpotent.PaperII.SymbolPresentationFree.Grading

/-! Finite decompositions by bracket length and homogeneous projections. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolComplex.Presentation
open scoped TensorProduct

variable {E Y W : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup W] [Module ℂ W]
    {j k n q : ℕ}

variable {x : Free E}

theorem proj_mem (q : ℕ) (x : Free E) : proj E q x ∈ part E q :=
  ((part E q).projectionOnto _ (complementary E q) x).property

theorem finite_sum (x : Free E) : ∀ᶠ n in atTop, ∑ j ∈ Finset.range n, proj E j x = x := by
  have t : x ∈ ⨆ j, part E j := (spans E).ge Submodule.mem_top
  induction t using Submodule.iSup_induction' _ with
  | zero => simp
  | add x y _ _ p q =>
    filter_upwards [p,q] with n a b
    simp only [map_add,Finset.sum_add_distrib,a,b]
  | mem j x h =>
    filter_upwards [eventually_gt_atTop j] with n a
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr a),proj_on h]
    exact fun k _ v => proj_off h v.symm

theorem components (S : Submodule ℂ (Free E)) (p : ∀ j, proj E j x ∈ S) : x ∈ S := by
  obtain ⟨n,t⟩ := (finite_sum x).exists
  exact t ▸ S.sum_mem (t := Finset.range n) (fun j _ => p j)

end SymbolComplex.Presentation

end QINilpotent.PaperII
