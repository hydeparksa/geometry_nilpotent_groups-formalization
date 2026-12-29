module

public import QINilpotent.PaperI.FreeDrift.Letters

/-! The bracket correction is fixed by all drift substitutions.
Thus composition adds parameters and negation gives the inverse. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry.Free
open Module PaperII
open scoped ContDiff

namespace Drift
variable {V ι T : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Fintype T] {c : ℕ} (D : Drift V ι T) (F : Model V c) (z : T → ℝ)

theorem linear_fixed {k : ι} (h : k ≠ D.y) : D.linear F z (F.i (D.b k)) = F.i (D.b k) :=
  (D.linear_lift F z _).trans (D.fixed F z h)

theorem linear_y : D.linear F z (F.i (D.b D.y)) = F.i (D.b D.y) + D.correction F z :=
  (D.linear_lift F z _).trans (D.distinguished F z)

theorem linear_correction (w : T → ℝ) : D.linear F z (D.correction F w) = D.correction F w := by
  rw [D.correction_apply,map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_smul,D.linear_ad,D.linear_fixed F z (D.hi t),D.linear_fixed F z (D.hj t)]

theorem linear_letters (w : T → ℝ) (v : V) :
    D.linear F z (D.letters F w v) = D.letters F (z+w) v := by
  rw [D.letter,map_add,map_smul,D.linear_lift,D.linear_correction,D.letter,D.letter,
    map_add,smul_add,add_assoc]

theorem hom_zero : D.hom F 0 = MonoidHom.id F.G := by
  refine F.ext fun v => ?_
  rw [D.hom_lift,D.letter,map_zero,smul_zero,add_zero]
  rfl

theorem hom_add (w : T → ℝ) : D.hom F (z+w) = (D.hom F z).comp (D.hom F w) := by
  refine F.ext fun v => ?_
  rw [MonoidHom.comp_apply,D.hom_lift,D.hom_lift,← D.exp_linear,D.linear_letters]

theorem linear_zero (x : F.L) : D.linear F 0 x = x := by
  apply F.e.exp.injective
  rw [D.exp_linear,D.hom_zero,MonoidHom.id_apply]

theorem linear_add (w : T → ℝ) (x : F.L) :
    D.linear F (z+w) x = D.linear F z (D.linear F w x) := by
  apply F.e.exp.injective
  rw [D.exp_linear,D.exp_linear,D.exp_linear,D.hom_add,MonoidHom.comp_apply]

end Drift

end QINilpotent.PaperI.Geometry.Free
