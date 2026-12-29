module

public import QINilpotent.PaperII.Shared.LinearSystem
public import Mathlib.Analysis.Complex.Basic

/-! Paper II §2, red:minimal. Character equations for the linear system.
Represent a complexified vector by its real and imaginary parts. The horizontal
character is a real-linear map into ℂ, equivalently a complex-linear
functional on the complexification. -/
@[expose] public section
namespace QINilpotent.PaperII

variable {V Z : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup Z] [Module ℝ Z]

noncomputable def complexMul (c : ℂ) (z : Z × Z) : Z × Z :=
  (c.re • z.1 - c.im • z.2, c.im • z.1 + c.re • z.2)

theorem complexMul.mul (c d : ℂ) (z : Z × Z) :
    complexMul c (complexMul d z) = complexMul (c*d) z := by
  apply Prod.ext <;> simp only [complexMul, Complex.mul_re, Complex.mul_im] <;> module

theorem complexMul.neg (c : ℂ) (z : Z × Z) : complexMul c (-z) = -complexMul c z := by
  apply Prod.ext <;> simp only [complexMul, Prod.fst_neg, Prod.snd_neg] <;> module

theorem complexMul.cancel {c : ℂ} (hc : c ≠ 0) {z : Z × Z} (h : complexMul c z = 0) : z = 0 := by
  have eq := congrArg (complexMul c⁻¹) h
  rw [complexMul.mul,inv_mul_cancel₀ hc] at eq
  simpa [complexMul] using! eq

def characterEquations (R : Triple V Z) (ξ : V →ₗ[ℝ] ℂ)
    (u : V × V) (w : V →ₗ[ℝ] Z × Z) (z : Z × Z) : Prop :=
  (∀ a v, complexMul (ξ v) (w a) = -(R.T a v u.1, R.T a v u.2)) ∧
  ∀ a, complexMul (ξ a) z = -w a

def noCharacters (R : Triple V Z) : Prop :=
  ∀ ξ : V →ₗ[ℝ] ℂ, ξ ≠ 0 → ∀ u w z, characterEquations R ξ u w z → u = 0 ∧ w = 0 ∧ z = 0

/-- Commuting the two scalar multiplications supplies the bracket
equation. It need not be added as an independent row. -/
theorem noCharacters_of_first {R : Triple V Z} (hs : R.first = ⊥) : noCharacters R := by
  intro ξ hξ u w z eq
  obtain ⟨hw,hz⟩ := eq
  have two (a v : V) : (R.T a v u.1,R.T a v u.2) = complexMul (ξ v * ξ a) z := by
    rw [← complexMul.mul,hz,complexMul.neg,hw,neg_neg]
  have symm (a v : V) : (R.T a v u.1,R.T a v u.2) = (R.T v a u.1,R.T v a u.2) := by
    rw [two,two,mul_comm]
  have vanish (b : V) (h : ∀ a v, R.T a v b = R.T v a b) : b = 0 := by
    suffices b ∈ R.first by rwa [hs,Submodule.mem_bot] at this
    apply R.mem_first.mpr
    intro x y
    have e := R.cyclic b x y
    rwa [R.skew y b x,h x y,add_neg_cancel_right] at e
  have hu : u = 0 := Prod.ext (vanish u.1 fun a v => (Prod.mk.inj (symm a v)).1)
    (vanish u.2 fun a v => (Prod.mk.inj (symm a v)).2)
  obtain ⟨b,hb⟩ : ∃ b, ξ b ≠ 0 := by
    by_contra! h
    exact hξ (LinearMap.ext h)
  have he : w = 0 := by
    apply LinearMap.ext
    intro a
    apply complexMul.cancel hb
    simpa [hu] using! hw a b
  exact ⟨hu,he,complexMul.cancel hb (by simpa [he] using hz b)⟩

end QINilpotent.PaperII
