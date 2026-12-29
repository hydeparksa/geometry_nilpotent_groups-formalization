module

public import QINilpotent.PaperI.ExampleHeis.Group
public import QINilpotent.PaperI.MarkSmall.Original

/-! The ordinary first and second coordinates for the contact model, and the scalar area pairing. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Heis
open Module Set Filter Topology
open scoped ContDiff

open Mark Cuts MeasureTheory
open scoped RealInnerProductSpace

noncomputable def γ : Plane →ₗ[ℝ] Plane →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ area
    (by intros; simp [area]; ring)
    (by intros; simp [area]; ring)
    (by intros; simp [area]; ring)
    (by intros; simp [area]; ring)

noncomputable def O : Ordinary e Plane ℝ where
  smooth := smooth
  p := hor
  q := LinearMap.snd _ _ _
  γ := γ
  skew v w := by change area _ _ = -area _ _; unfold area; ring
  kill v w := by rw [bracket]; simp [hor,Z]
  br v w := by
    rw [bracket]
    change (area v.1 w.1 • Z).2 = area v.1 w.1
    simp [Z]

noncomputable def π₁ : Dual ℝ Plane := LinearMap.fst _ _ _
noncomputable def π₂ : Dual ℝ Plane := LinearMap.snd _ _ _

theorem row (l : Dual ℝ Plane) : l = l (1,0) • π₁ + l (0,1) • π₂ := by
  apply LinearMap.ext
  intro v
  change l v = l (1,0)*v.1+l (0,1)*v.2
  rw [mul_comm,mul_comm _ v.2,← smul_eq_mul,← smul_eq_mul,← map_smul,← map_smul,← map_add]
  simp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem vector (p : Values Plane E) :
    p = simple (1,0) (p π₁) + simple (0,1) (p π₂) := by
  apply LinearMap.ext
  intro l
  conv => lhs; rw [row l]
  simp [simple_apply]

theorem pairing (p q : Values Plane E) :
    pair O.γ p q = ⟪p π₁,q π₂⟫ - ⟪p π₂,q π₁⟫ := by
  conv => lhs; rw [vector p,vector q]
  simp only [map_add,LinearMap.add_apply,on_simple]
  change _ • area _ _ + _ • area _ _ + (_ • area _ _ + _ • area _ _) = _
  simp [area,sub_eq_add_neg,add_comm]

end QINilpotent.PaperI.Examples.Heis
