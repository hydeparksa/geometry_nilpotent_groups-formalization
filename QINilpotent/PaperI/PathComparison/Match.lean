module

public import QINilpotent.PaperI.PathBounds.Top

/-! Comparing two families of fields with a common saving on their difference. -/
@[expose] public section
namespace QINilpotent.PaperI.Detection
open Module Set
open Mark Scaling Filter Topology MeasureTheory
open scoped ENNReal Pointwise

variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {r : I → ℝ} {a b : ℝ} {f g : I → Ω → ℝ}
variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {x y : I → Ω → E} {z : I → Ω → F}
variable {ε : ℝ} {w : I → Ω → F} {D : Bisection μ I}

structure Match (μ : Measure Ω) (r : I → ℝ) (a ε : ℝ) (x y : I → Ω → E) : Prop where
  left : Growth μ r a x
  right : Growth μ r a y
  diff : Growth μ r (a-ε) (fun i ω => x i ω - y i ω)

namespace Match

theorem of_left (h : Growth μ r a x) (le : 0 ≤ ε)
    (k : Growth μ r (a-ε) (fun i ω => x i ω - y i ω)) : Match μ r a ε x y :=
  ⟨h,(h.sub (k.raise (sub_le_self _ le))).congr (by intro i; simp),k⟩

theorem symm (h : Match μ r a ε x y) : Match μ r a ε y x :=
  ⟨h.right,h.left,by simpa only [neg_one_smul,neg_sub] using h.diff.scale (-1)⟩

theorem linear (h : Match μ r a ε x y) (A : E →ₗ[ℝ] F) :
    Match μ r a ε (fun i ω => A (x i ω)) (fun i ω => A (y i ω)) :=
  ⟨h.left.linear A,h.right.linear A,by simpa only [map_sub] using h.diff.linear A⟩

theorem before (h : Match μ D.size a ε x y) :
    Match μ D.size a ε (D.before x) (D.before y) :=
  ⟨h.left.before,h.right.before,h.diff.before⟩

theorem after (h : Match μ D.size a ε x y) :
    Match μ D.size a ε (D.after x) (D.after y) :=
  ⟨h.left.after,h.right.after,h.diff.after⟩

theorem bilinear [FiniteDimensional ℝ E] {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    (h : Match μ r a ε x y) (k : Match μ r b ε z w) (B : E →ₗ[ℝ] F →ₗ[ℝ] Z) :
    Match μ r (a+b) ε (fun i ω => B (x i ω) (z i ω)) (fun i ω => B (y i ω) (w i ω)) := by
  refine ⟨h.left.bilinear k.left B,h.right.bilinear k.right B,?_⟩
  have t := (h.diff.bilinear k.left B).raise (by linarith : a-ε+b ≤ a+b-ε)
  have s := (h.right.bilinear k.diff B).raise (by linarith : a+(b-ε) ≤ a+b-ε)
  apply (t.add s).congr
  intro i
  exact Eventually.of_forall fun ω => by simp only [map_sub,LinearMap.sub_apply]; abel

end Match

end QINilpotent.PaperI.Detection
