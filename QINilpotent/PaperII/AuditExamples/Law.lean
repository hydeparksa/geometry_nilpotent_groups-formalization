module

public import QINilpotent.PaperII.AuditDistance.Criterion

/-! Paper II, §1. A two-generator group of class at most three in exponential coordinates. A linear map on the third layer parametrises its central quotients. -/
@[expose] public section
namespace QINilpotent.PaperII.Audit.Examples
open Module Set Filter Topology Metric NNReal
open scoped ContDiff

abbrev Plane := ℝ × ℝ

abbrev L (Z : Type*) := Plane × ℝ × Z

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (q : Plane →ₗ[ℝ] Z)

noncomputable def area (x y : Plane) := x.1*y.2 - x.2*y.1

noncomputable def correction (x : Plane) (w : ℝ) (y : Plane) (s : ℝ) :=
  (s/2) • x - (w/2) • y + (area x y/12) • (x-y)

theorem cocycle (x y z : Plane) (u v w : ℝ) :
    correction x u y v + correction (x+y) (u+v+area x y/2) z w =
    correction y v z w + correction x u (y+z) (v+w+area y z/2) := by
  ext <;> simp [correction,area] <;> ring

noncomputable def mul (x y : L Z) : L Z :=
  (x.1+y.1, x.2.1+y.2.1+area x.1 y.1/2,
    x.2.2+y.2.2 + q (correction x.1 x.2.1 y.1 y.2.1))

theorem assoc (x y z : L Z) : mul q (mul q x y) z = mul q x (mul q y z) := by
  have t := congrArg q (cocycle x.1 y.1 z.1 x.2.1 y.2.1 z.2.1)
  rw [map_add,map_add] at t
  apply Prod.ext (add_assoc _ _ _)
  apply Prod.ext
  · simp [mul,area]
    ring
  dsimp only [mul]
  rw [add_assoc (x.2.2+y.2.2),add_comm (q _) z.2.2,← add_assoc,add_assoc _ (q _),t]
  abel

theorem left_unit (x : L Z) : mul q 0 x = x := by simp [mul,correction,area]

theorem right_unit (x : L Z) : mul q x 0 = x := by simp [mul,correction,area]

theorem line (x : L Z) (s t : ℝ) : (s+t) • x = mul q (s • x) (t • x) := by
  have a : area (s • x.1) (t • x.1) = 0 := by simp [area]; ring
  have b : correction (s • x.1) (s*x.2.1) (t • x.1) (t*x.2.1) = 0 := by
    ext <;> simp [correction,a] <;> ring
  simp [mul,a,b,add_smul]
  rfl

theorem left_inv (x : L Z) : mul q (-x) x = 0 := by
  simpa only [neg_add_cancel,zero_smul,neg_one_smul,one_smul] using (line q x (-1) 1).symm

end QINilpotent.PaperII.Audit.Examples
