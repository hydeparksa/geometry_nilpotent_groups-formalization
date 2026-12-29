module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import QINilpotent.Common.Polynomial.Linear
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! Polynomial identities for real vector-valued paths may be checked at nonnegative integer times. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving.Newton
open Module Set
open Algebra Polynomial

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

theorem real_polynomial {f : ℝ → ℝ} (h : PolynomialMap f) :
    ∃ p : ℝ[X], ∀ x, f x = p.eval x := by
  induction h with
  | const a => exact ⟨C a,fun x => (eval_C).symm⟩
  | add _ _ p q =>
    obtain ⟨p,hp⟩ := p
    obtain ⟨q,hq⟩ := q
    exact ⟨p+q,fun x => by simp only [eval_add,hp,hq]⟩
  | factor l _ p =>
    obtain ⟨p,hp⟩ := p
    refine ⟨(X * C (l 1)) * p,fun x => ?_⟩
    simp only [eval_mul,eval_X,eval_C,hp,smul_eq_mul]
    have eq := map_smul l x (1:ℝ)
    rw [smul_eq_mul,smul_eq_mul,mul_one] at eq
    rw [eq]

theorem poly_eval (p : ℝ[X]) : PolynomialMap (fun x => p.eval x) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [eval_add]; exact hp.add hq
  | monomial n a =>
    simp only [eval_monomial]
    exact (PolynomialMap.const a).smul (PolynomialMap.identity.pow n)

theorem agree {f g : ℝ → E} (hf : PolynomialMap f) (hg : PolynomialMap g)
    (h : ∀ n : ℕ, f n = g n) (x : ℝ) : f x = g x := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℝ _).mp
  intro l
  obtain ⟨p,hp⟩ := real_polynomial (hf.map l)
  obtain ⟨q,hq⟩ := real_polynomial (hg.map l)
  have he : p = q := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ))).mono ?_
    rintro _ ⟨n,rfl⟩
    exact (hp _).symm.trans ((congrArg l (h n)).trans (hq _))
  rw [map_sub,hp,hq,he,sub_self]

end QINilpotent.PaperI.Moving.Newton
