module

public import QINilpotent.PaperI.ExampleContact.Taylor

/-! A contact generating function, with phase a horizontal or central angle. Its vertical equation is a uniform contraction for small time. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Contact
open Module Set Filter Topology
open scoped ContDiff
open Heis (Plane V area)
open Real Metric
open scoped NNReal

structure Recipe where
  α : ℝ
  β : ℝ
  H : Plane → ℝ
  U : Plane → ℝ
  W : Plane → ℝ
  energy : Strip H
  first : Strip U
  second : Strip W
  derivative : ∀ p : Plane, ∀ a : Plane, fderiv ℝ H p a = U p * a.1 + W p * a.2

namespace Recipe
variable (D : Recipe)

noncomputable def b (y : ℝ) := D.β * y - D.α

noncomputable def equation (t : ℝ) (p : Plane) (q : ℝ) :=
  p.2 + t * D.b p.2 * D.U (p.1,q)

theorem small :
    ∃ δ > 0, ∀ t : ℝ, |t| < δ → ∀ p : Plane, p.2 ∈ Ioo (0:ℝ) 1 →
      Implicit.Small (D.equation t p) := by
  obtain ⟨K,hK⟩ := D.first.lip
  let B := |D.β| + |D.α|
  have hb : 0 ≤ B := by unfold B; positivity
  refine ⟨1/(B*K+1),by positivity,fun t ht p hp => ?_⟩
  have hd : |D.b p.2| ≤ B :=
    (abs_sub _ _).trans (add_le_add (by
      rw [abs_mul,abs_of_pos hp.1]
      exact mul_le_of_le_one_right (abs_nonneg _) hp.2.le) le_rfl)
  let c := |t * D.b p.2| * K
  have hc : c < 1 := by
    refine lt_of_le_of_lt ?_ ((lt_div_iff₀ (by positivity)).mp ht)
    rw [show c = |t| * |D.b p.2| * K by simp [c,abs_mul],mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hd K.coe_nonneg).trans
      (le_add_of_nonneg_right zero_le_one)) (abs_nonneg _)
  refine ⟨⟨c,by unfold c; positivity⟩,hc,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  change dist (_+_*D.U _) (_+_*D.U _) ≤ c * dist x y
  rw [dist_add_left,dist_eq_norm,← mul_sub,norm_mul,Real.norm_eq_abs]
  unfold c
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  simpa only [dist_eq_norm,Prod.mk_sub_mk,sub_self,Prod.norm_def,norm_zero,max_eq_right
    (norm_nonneg _)] using hK.dist_le_mul (p.1,x) (p.1,y)

noncomputable def δ := D.small.choose

theorem pos : 0 < D.δ := D.small.choose_spec.1

theorem contraction {t : ℝ} (ht : |t| < D.δ) {p : Plane} (hp : p.2 ∈ Ioo (0:ℝ) 1) :
    Implicit.Small (D.equation t p) :=
  D.small.choose_spec.2 _ ht _ hp

end Recipe

end QINilpotent.PaperI.Examples.Contact
