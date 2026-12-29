module

public import QINilpotent.PaperI.MovingJordan.Part

/-! Polynomial actions by precomposition and postcomposition on a space of linear maps. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving.Jordan
open Module Set
open Algebra Polynomial

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {A S : Module.End ℝ E} {B T : Module.End ℝ F}

noncomputable def pre (F : Type*) [AddCommGroup F] [Module ℝ F] (A : Module.End ℝ E) :
    Module.End ℝ (E →ₗ[ℝ] F) := LinearMap.lcomp ℝ F A

noncomputable def post (E : Type*) [AddCommGroup E] [Module ℝ E] (B : Module.End ℝ F) :
    Module.End ℝ (E →ₗ[ℝ] F) := LinearMap.compRight ℝ B

theorem pre_apply (A : Module.End ℝ E) (f : E →ₗ[ℝ] F) (x : E) :
    pre F A f x = f (A x) := rfl

theorem post_apply (B : Module.End ℝ F) (f : E →ₗ[ℝ] F) (x : E) :
    post E B f x = B (f x) := rfl

theorem commute (A : Module.End ℝ E) (B : Module.End ℝ F) : Commute (pre F A) (post E B) :=
  rfl

theorem pre_pow (A : Module.End ℝ E) (n : ℕ) (f : E →ₗ[ℝ] F) (x : E) :
    (pre F A ^ n) f x = f ((A^n) x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,pre_apply,ih,pow_succ,mul_apply_eq_comp]

theorem post_pow (B : Module.End ℝ F) (n : ℕ) (f : E →ₗ[ℝ] F) (x : E) :
    (post E B ^ n) f x = (B^n) (f x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,post_apply,ih,pow_succ',mul_apply_eq_comp]

theorem pre_poly (A : Module.End ℝ E) (p : ℝ[X]) (f : E →ₗ[ℝ] F) (x : E) :
    aeval (pre F A) p f x = f (aeval A p x) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add,LinearMap.add_apply,hp,hq]
  | monomial n a =>
    simp only [aeval_monomial,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,
      LinearMap.smul_apply,pre_pow,map_smul]

theorem post_poly (B : Module.End ℝ F) (p : ℝ[X]) (f : E →ₗ[ℝ] F) (x : E) :
    aeval (post E B) p f x = aeval B p (f x) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add,LinearMap.add_apply,hp,hq]
  | monomial n a =>
    simp only [aeval_monomial,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,
      LinearMap.smul_apply,post_pow]

end QINilpotent.PaperI.Moving.Jordan
