module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.Basic.Real.Basic

/-! Ordinary real polynomials with values in a vector space.
Use constants, sums and multiplication by linear forms as generators.
The same definition works on logarithmic coordinates in both papers. -/
@[expose] public section
namespace QINilpotent
open Module

variable {E F W : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] [AddCommGroup W] [Module ℝ W]
    {f g : E → F} {p : E → ℝ} {h : E → W}

inductive PolynomialMap : (E → F) → Prop
  | const (a : F) : PolynomialMap (fun _ => a)
  | add {f g : E → F} : PolynomialMap f → PolynomialMap g → PolynomialMap (fun x => f x + g x)
  | factor (l : E →ₗ[ℝ] ℝ) {f : E → F} : PolynomialMap f → PolynomialMap (fun x => l x • f x)

theorem PolynomialMap.sum {ι : Type*} (s : Finset ι) {u : ι → E → F}
    (m : ∀ i ∈ s, PolynomialMap (u i)) : PolynomialMap (fun x => ∑ i ∈ s, u i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .const _
  | insert i s n ih =>
    simp only [Finset.sum_insert n]
    exact .add (m _ (Finset.mem_insert_self _ _)) (ih fun j a => m j (Finset.mem_insert_of_mem a))

theorem PolynomialMap.map (m : PolynomialMap f) (A : F →ₗ[ℝ] W) :
    PolynomialMap (fun x => A (f x)) := by
  induction m with
  | const => exact .const _
  | add _ _ u v => simp only [map_add]; exact .add u v
  | factor l _ u => simp only [map_smul]; exact .factor l u

theorem PolynomialMap.neg (m : PolynomialMap f) : PolynomialMap (fun x => -f x) :=
  m.map (-LinearMap.id)

theorem PolynomialMap.sub (m : PolynomialMap f) (n : PolynomialMap g) :
    PolynomialMap (fun x => f x - g x) := by
  simp only [sub_eq_add_neg]
  exact m.add n.neg

theorem PolynomialMap.bilinear {U : Type*} [AddCommGroup U] [Module ℝ U]
    (m : PolynomialMap f) (n : PolynomialMap h)
    (A : F →ₗ[ℝ] W →ₗ[ℝ] U) : PolynomialMap (fun x => A (f x) (h x)) := by
  induction m with
  | const a => exact n.map (A a)
  | add _ _ u v => simp only [map_add,LinearMap.add_apply]; exact .add u v
  | factor l _ u => simp only [map_smul,LinearMap.smul_apply]; exact .factor l u

theorem PolynomialMap.smul (m : PolynomialMap p) (n : PolynomialMap f) :
    PolynomialMap (fun x => p x • f x) := by
  induction m with
  | const c => exact n.map (c • LinearMap.id)
  | add _ _ u v => simp only [add_smul]; exact .add u v
  | factor l _ u => simp only [smul_assoc]; exact .factor l u

theorem PolynomialMap.comp {b : F → W} (m : PolynomialMap b) (n : PolynomialMap f) :
    PolynomialMap (fun x => b (f x)) := by
  induction m with
  | const => exact .const _
  | add _ _ u v => exact .add u v
  | factor l _ u => exact (n.map l).smul u

end QINilpotent
