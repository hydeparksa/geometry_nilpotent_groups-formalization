module

public import QINilpotent.PaperI.FlagFixed.PartialSum

/-! Coordinates in the cube record selected jumps. Their sum at a vector is clipped to the unit interval before taking a new filtration. -/
@[expose] public section
namespace QINilpotent.PaperI.Flag
open Module Set
open Filter Topology Metric MeasureTheory Measure PaperII.Degree
open scoped ContDiff

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
open scoped Classical

structure Trial (V : Type*) where
  a : V → ℝ
  finite : (Set.range a).Finite
  bound : ∀ x, a x ∈ Icc (0 : ℝ) 1

namespace Trial
variable (s : Finset (Submodule ℝ V)) (u : s → ℝ)

noncomputable def ofCube : Trial V where
  a x := max 0 (min 1 (∑ S : s, if x ∈ S.val then u S else 0))
  finite := by
    refine (Set.finite_range (fun c : s → Prop =>
      max 0 (min 1 (∑ S : s, if c S then u S else 0)))).subset ?_
    rintro _ ⟨x,rfl⟩
    exact ⟨fun S => x ∈ S.val,rfl⟩
  bound _ := ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem cube_distance (v : s → ℝ) (x : V) :
    |(ofCube s u).a x - (ofCube s v).a x| ≤ (Fintype.card s : ℝ) * dist u v := by
  let c := (Fintype.card s : ℝ) * dist u v
  have nc : 0 ≤ c := by unfold c; positivity
  apply (abs_max_sub_max_le_max _ _ _ _).trans
  refine max_le (by simpa [c] using nc) ((abs_min_sub_min_le_max _ _ _ _).trans
    (max_le (by simpa [c] using nc) ?_))
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have m (i : s) : |(if x ∈ i.val then u i else 0) - (if x ∈ i.val then v i else 0)| ≤
      dist u v := by
    split
    · exact (Real.dist_eq _ _).ge.trans (dist_le_pi_dist u v i)
    · simp
  simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul Finset.univ _ _ (fun i _ => m i)

theorem jump_sum (b : Height V) (n : ∀ x, 0 ≤ b.val x) :
    (ofCube s (fun S => b.jump S.val)).a = b.total s := by
  funext x
  change max 0 (min 1 (∑ S : s, b.piece S.val x)) = _
  rw [← Finset.sum_subtype s (p := fun S => S ∈ s) (fun _ => Iff.rfl) (fun S => b.piece S x)]
  change max 0 (min 1 (b.total s x)) = _
  rw [min_eq_right ((b.subtotal s n x).trans (b.top _)),max_eq_right (b.total_nonneg s x)]

end Trial

end QINilpotent.PaperI.Flag
