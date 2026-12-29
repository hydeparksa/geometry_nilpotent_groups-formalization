module

public import QINilpotent.PaperI.TwistedSecond.Difference

/-! Only the mixed term requires a choice of limit extension under a change of gauge. -/
@[expose] public section
namespace QINilpotent.PaperI.Mark
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace

universe u
variable {E L : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {U W : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {S : Action G E}
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {P : ℕ → Space S} {A B : Coeff e U} {p q : ℕ → Values U E} {u : Values U E}
    {x y : L →ₗ[ℝ] Values U E}
    (hp : ∀ j f, A.rows.Solves (P j) x (p j) f) (hq : ∀ j f, B.rows.Solves (P j) y (q j) f)
    (act : ∀ a, A.r a = B.r a)
    (hu : ∀ a f, S.HasD e a (u f) ((y a - x a - push (A.r a) u) f))

namespace Relative
variable [FiniteDimensional ℝ U] (γ : U →ₗ[ℝ] U →ₗ[ℝ] W)
    (sk : ∀ a b, γ a b = -γ b a) (t : L → Module.End ℝ W)
    (eqv : ∀ a v w, t a (γ v w) = γ (A.r a v) w + γ v (A.r a w))


variable [FiniteDimensional ℝ W] [FiniteDimensional ℝ L]
    (law : smoothLaw e) (hP : Common e P) (cen : Centred S u)
variable (F : (ℕ → ℝ) →ₗ[ℝ] ℝ)
    (correct : ∀ t a, Tendsto t atTop (𝓝 a) → F t = a)
include hp hq act hu sk eqv law hP cen correct

theorem evaluated (a : L) (l : Dual ℝ W) :
    F (fun j => l (K γ (P j) (q j) y a)) - F (fun j => l (K γ (P j) (p j) x a)) =
      l ((1/2:ℝ) • (t a (vectorLimit F (fun j => pair γ (p j) u)) + pair γ u (x a + y a))) := by
  let z := fun j => pair γ (p j) u
  let r := fun j => l (pair γ (cut (P j) u) (x a + y a))
  have hr : F r = l (pair γ u (x a + y a)) := correct _ _ (limit_left γ hP cen _ l)
  have he : (fun j => l (K γ (P j) (q j) y a)) - (fun j => l (K γ (P j) (p j) x a)) =
      (1/2:ℝ) • ((fun j => (l.comp (t a)) (z j)) + r) := by
    funext j
    rw [Pi.sub_apply,← map_sub,difference (hp j) (hq j) act hu γ sk t eqv law (hP.cut j),
      map_smul l,map_add l]
    rfl
  rw [← map_sub,he,map_smul F,map_add F,hr,← vectorLimit_eval,map_smul l,map_add l]
  rfl

end Relative

end QINilpotent.PaperI.Mark
