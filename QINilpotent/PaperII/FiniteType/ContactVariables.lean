module

public import QINilpotent.PaperII.FiniteType.Evaluation
public import QINilpotent.PaperII.Shared.Characters

/-! Paper II §2, red:minimal. Test vector-valued unknowns against their
real dual spaces. At a character this gives complex-valued linear forms
on the duals, or equivalently pairs of real vectors. -/
@[expose] public section
namespace QINilpotent.PaperII.FiniteType
open Module

variable {V Z M : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup Z] [Module ℝ Z]
    [AddCommGroup M] [Module ℝ M]

/-- The three groups of scalar unknowns in degrees two, one and zero. -/
structure Components (V Z M : Type*) [AddCommGroup V] [Module ℝ V]
    [AddCommGroup Z] [Module ℝ Z] [AddCommGroup M] [Module ℝ M] where
  u : Dual ℝ V →ₗ[ℝ] M
  w : V →ₗ[ℝ] Dual ℝ Z →ₗ[ℝ] M
  z : Dual ℝ Z →ₗ[ℝ] M

def Components.solves [Module ℂ M] (F : Components V Z M) (R : Triple V Z)
    (X : V → End ℂ M) : Prop :=
  (∀ a v l, X v (F.w a l) + F.u (l.comp (R.T a v)) = 0) ∧
  (∀ a l, X a (F.z l) + F.w a l = 0)

noncomputable def pairRead (f : Dual ℝ V) (x : V × V) : ℂ := ⟨f x.1,f x.2⟩

theorem pairRead_neg (f : Dual ℝ V) (x : V × V) :
    pairRead f (-x) = -pairRead f x := by
  apply Complex.ext <;> simp [pairRead]

theorem pairRead_mul (f : Dual ℝ V) (c : ℂ) (x : V × V) :
    pairRead f (complexMul c x) = c * pairRead f x := by
  apply Complex.ext <;> simp [pairRead,complexMul,Complex.mul_re,Complex.mul_im,add_comm]

theorem pairRead_ext {x y : V × V} (h : ∀ f : Dual ℝ V, pairRead f x = pairRead f y) :
    x = y := by
  apply Prod.ext
  · apply (Module.eval_apply_injective ℝ (V := V))
    exact LinearMap.ext fun f => congrArg Complex.re (h f)
  · apply (Module.eval_apply_injective ℝ (V := V))
    exact LinearMap.ext fun f => congrArg Complex.im (h f)

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ Z]

noncomputable def recover (V : Type*) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] :
    (Dual ℝ V →ₗ[ℝ] ℂ) →ₗ[ℝ] V × V :=
  ((evalEquiv ℝ V).symm.toLinearMap.comp (Complex.reLm.compRight ℝ)).prod
    ((evalEquiv ℝ V).symm.toLinearMap.comp (Complex.imLm.compRight ℝ))

theorem pairRead_recover (f : Dual ℝ V) (p : Dual ℝ V →ₗ[ℝ] ℂ) :
    pairRead f (recover V p) = p f := by
  apply Complex.ext <;> simp [pairRead,recover,apply_evalEquiv_symm_apply]

theorem recover_zero {p : Dual ℝ V →ₗ[ℝ] ℂ} (hp : recover V p = 0) : p = 0 := by
  apply LinearMap.ext
  intro f
  rw [← pairRead_recover f p,hp]
  apply Complex.ext <;> simp [pairRead]

theorem Components.at_character (F : Components V Z ℂ) {R : Triple V Z}
    (test : noCharacters R) {ξ : V →ₗ[ℝ] ℂ} (ne : ξ ≠ 0)
    (h : F.solves R (scalars ξ)) :
    F.u = 0 ∧ F.w = 0 ∧ F.z = 0 := by
  let u := recover V F.u
  let w := (recover Z).comp F.w
  let z := recover Z F.z
  have sys : characterEquations R ξ u w z := by
    constructor
    · intro a v
      apply pairRead_ext
      intro f
      rw [pairRead_mul,pairRead_neg]
      have eq : pairRead f (R.T a v u.1,R.T a v u.2) = F.u (f.comp (R.T a v)) :=
        pairRead_recover (f.comp (R.T a v)) _
      rw [eq,show w a = recover Z (F.w a) from rfl,pairRead_recover]
      exact eq_neg_of_add_eq_zero_left (h.1 a v f)
    · intro a
      apply pairRead_ext
      intro f
      rw [pairRead_mul,pairRead_neg,show w a = recover Z (F.w a) from rfl,
        pairRead_recover,pairRead_recover]
      exact eq_neg_of_add_eq_zero_left (h.2 a f)
  obtain ⟨hu,hw,hz⟩ := test ξ ne u w z sys
  exact ⟨recover_zero hu,LinearMap.ext fun v => recover_zero (LinearMap.congr_fun hw v),
    recover_zero hz⟩

end QINilpotent.PaperII.FiniteType
