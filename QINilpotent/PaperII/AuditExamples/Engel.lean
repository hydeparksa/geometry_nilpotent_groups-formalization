module

public import QINilpotent.PaperII.AuditExamples.Lipschitz

/-! A nontrivial piecewise shear cannot preserve inversion. It gives a bilipschitz self-map of the Engel group fixing the identity which is not the translate of any automorphism. -/
@[expose] public section
namespace QINilpotent.PaperII.Audit.Examples
open Module Set Filter Topology Metric NNReal
open scoped ContDiff



theorem shear_one (a : ℝ) : shear a 1 = 1 := ite_eq_left le_rfl

theorem shear_counterexample (a : ℝ) (ne : a ≠ 0) :
    ¬ ∃ (g : Engel) (U : Engel →* Engel), ∀ x, shear a x = g * U x := by
  rintro ⟨g,U,u⟩
  have b := u 1
  rw [shear_one,map_one,mul_one] at b
  have t : shear a (hor (-X)) = (shear a (hor X))⁻¹ := by
    rw [u,u,← b,one_mul,one_mul,hor,hor,map_neg,ExpChart.neg,map_inv]
  have n : axis (hor (-X)) ≤ 0 := by change (-1 : ℝ) ≤ 0; norm_num
  have p : ¬ axis (hor X) ≤ 0 := by change ¬ (1 : ℝ) ≤ 0; norm_num
  rw [shear,shear,ite_eq_left n,ite_eq_right p,skew_hor] at t
  change (e single).exp (incl ℝ (-X)) = ((e single).exp (incl ℝ (skew a X)))⁻¹ at t
  rw [← ExpChart.neg] at t
  have z := congrArg (fun x : L ℝ => x.1.2) ((e single).exp.injective t)
  simp [incl,skew,X] at z
  exact ne z

theorem engel_example : ∃ F : Engel ≃ Engel,
    bilipschitz (e single) (incl ℝ) F ∧ F 1 = 1 ∧
    ¬ ∃ (g : Engel) (U : Engel →* Engel), ∀ x, F x = g * U x :=
  ⟨shearEquiv 1,shear_bilipschitz 1,shear_one 1,shear_counterexample 1 one_ne_zero⟩

end QINilpotent.PaperII.Audit.Examples
