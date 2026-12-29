module

public import QINilpotent.PaperII.SymbolComplexVector.Scalar

/-! Extension of linear and bilinear maps. A complex row is determined by its values on real generators. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolComplex
open SymbolTest
open scoped TensorProduct

variable {E F J : Type*} [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]
    [AddCommMonoid J] [Module ℝ J]
    {M : Type*} [AddCommGroup M] [Module ℂ M] [Module ℝ M] [IsScalarTower ℝ ℂ M]

noncomputable abbrev row (f : Vec E →ₗ[ℂ] M) : E →ₗ[ℝ] M :=
  (LinearMap.liftBaseChangeEquiv ℂ).symm f

theorem row_apply (f : Vec E →ₗ[ℂ] M) (x : E) : row f x = f (inc x) := rfl
theorem extC_row (f : Vec E →ₗ[ℂ] M) : extC (row f) = f :=
  (LinearMap.liftBaseChangeEquiv ℂ).apply_symm_apply f
theorem row_extC (f : E →ₗ[ℝ] M) : row (extC f) = f :=
  (LinearMap.liftBaseChangeEquiv ℂ).symm_apply_apply f

theorem base_ext {f g : Vec E →ₗ[ℂ] M} (h : ∀ x, f (inc x) = g (inc x)) : f = g :=
  (LinearMap.liftBaseChangeEquiv ℂ).symm.injective (LinearMap.ext h)

theorem base_comp (g : F →ₗ[ℝ] J) (f : E →ₗ[ℝ] F) :
    base (g.comp f) = (base g).comp (base f) := base_ext fun _ => rfl

theorem extC_comp (g : F →ₗ[ℝ] M) (f : E →ₗ[ℝ] F) :
    extC (g.comp f) = (extC g).comp (base f) := base_ext fun x => by
  rw [extC_inc,LinearMap.comp_apply,LinearMap.comp_apply,base_inc,extC_inc]

theorem base_onto {f : E →ₗ[ℝ] F} (h : Function.Surjective f) :
    Function.Surjective (base f) := by
  intro u
  obtain ⟨x,hx⟩ := h (re u)
  obtain ⟨y,hy⟩ := h (im u)
  exact ⟨inc x + Complex.I • inc y, by rw [map_add,map_smul,base_inc,base_inc,hx,hy,expansion]⟩

noncomputable def base₂ (b : E →ₗ[ℝ] F →ₗ[ℝ] J) : Vec E →ₗ[ℂ] Vec F →ₗ[ℂ] Vec J :=
  ((LinearMap.baseChangeHom ℝ ℂ F J).comp b).liftBaseChange ℂ

theorem base₂_inc (b : E →ₗ[ℝ] F →ₗ[ℝ] J) (x : E) :
    base₂ b (inc x) = base (b x) := one_smul ℂ (base (b x))

noncomputable def extC₂ (b : E →ₗ[ℝ] F →ₗ[ℝ] M) : Vec E →ₗ[ℂ] Vec F →ₗ[ℂ] M :=
  (((LinearMap.liftBaseChangeEquiv ℂ).toLinearMap.restrictScalars ℝ).comp b).liftBaseChange ℂ

theorem extC₂_inc (b : E →ₗ[ℝ] F →ₗ[ℝ] M) (x : E) :
    extC₂ b (inc x) = extC (b x) := one_smul ℂ (extC (b x))

noncomputable def co (l : Dual ℝ E) : Dual ℂ (Vec E) := extC (Complex.ofRealCLM.toLinearMap.comp l)

theorem co_inc (l : Dual ℝ E) (x : E) : co l (inc x) = l x := extC_inc _ _

theorem co_decomp (l : Dual ℂ (Vec E)) :
    co (Complex.reLm.comp (row l)) + Complex.I • co (Complex.imLm.comp (row l)) = l := by
  apply base_ext
  intro x
  rw [LinearMap.add_apply,LinearMap.smul_apply,co_inc,co_inc,smul_eq_mul,mul_comm]
  exact Complex.re_add_im (l (inc x))

theorem dual_induction {motive : Dual ℂ (Vec E) → Prop} (l : Dual ℂ (Vec E))
    (real : ∀ a, motive (co a)) (add : ∀ a b, motive a → motive b → motive (a+b))
    (mul : ∀ (r : ℂ) a, motive a → motive (r • a)) : motive l := by
  rw [← co_decomp l]
  exact add _ _ (real _) (mul _ _ (real _))

end SymbolComplex

end QINilpotent.PaperII
