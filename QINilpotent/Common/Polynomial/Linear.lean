module

public import QINilpotent.Common.Polynomial.Basic
public import Mathlib.LinearAlgebra.Dimension.Free

/-! Linear maps and assembling a finite family of polynomials. -/
@[expose] public section
namespace QINilpotent
open Module

variable {E F W : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] [AddCommGroup W] [Module ℝ W]
    {f g : E → F} {p : E → ℝ} {h : E → W}

theorem PolynomialMap.identity [FiniteDimensional ℝ E] : PolynomialMap (fun x : E => x) := by
  let b := Module.finBasis ℝ E
  have t : (fun x : E => x) = fun x => ∑ j, b.coord j x • b j :=
    funext fun x => (b.sum_repr x).symm
  rw [t]
  exact .sum _ fun j _ => .factor (b.coord j) (.const (b j))

theorem PolynomialMap.linear [FiniteDimensional ℝ E] (A : E →ₗ[ℝ] F) :
    PolynomialMap (fun x => A x) := identity.map A

theorem PolynomialMap.pi {ι : Type*} [Fintype ι] {U : ι → Type*}
    [∀ j, AddCommGroup (U j)] [∀ j, Module ℝ (U j)] {b : E → (j : ι) → U j}
    (m : ∀ j, PolynomialMap (fun x => b x j)) : PolynomialMap b := by
  classical
  have e : b = fun x => ∑ j, LinearMap.single ℝ U j (b x j) := by
    funext x k
    rw [Finset.sum_apply,Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
    · simp
    intro j _ n
    simp [Pi.single_eq_of_ne (Ne.symm n)]
  rw [e]
  exact .sum _ fun j _ => (m j).map (LinearMap.single ℝ U j)

theorem PolynomialMap.pow {A : Type*} [Ring A] [Algebra ℝ A] {g : E → A}
    (m : PolynomialMap g) (n : ℕ) : PolynomialMap (fun x => (g x)^n) := by
  induction n with
  | zero => simp only [pow_zero]; exact .const _
  | succ n ih =>
    simp only [pow_succ]
    exact ih.bilinear m (LinearMap.mul ℝ A)

end QINilpotent
