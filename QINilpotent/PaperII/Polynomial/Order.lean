module

public import QINilpotent.PaperII.Polynomial.Multiplier

/-! Ordinary polynomials of degree strictly below n. The generators
are constants and products by arbitrary real linear forms. The
coefficients are complex. Order zero contains only zero. -/
@[expose] public section
namespace QINilpotent.PaperII.Weak
open Module MeasureTheory Measure Filter Topology Set Metric
open scoped ContDiff

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]

inductive Poly : ℕ → (L → ℂ) → Prop
  | zero (n : ℕ) : Poly n (fun _ => 0)
  | const (n : ℕ) (c : ℂ) : Poly (n+1) (fun _ => c)
  | add {n : ℕ} {p q : L → ℂ} : Poly n p → Poly n q → Poly n (fun x => p x + q x)
  | mul {n : ℕ} (l : L →ₗ[ℝ] ℝ) {p : L → ℂ} :
      Poly n p → Poly (n+1) (fun x => l x • p x)

variable {n m : ℕ} {p q : L → ℂ}

theorem Poly.weaken (h : Poly n p) : Poly (n+1) p := by
  induction h with
  | zero => exact .zero _
  | const => exact .const _ _
  | add _ _ h k => exact .add h k
  | mul l _ h => exact .mul l h

theorem Poly.mono (h : Poly n p) (le : n ≤ m) : Poly m p := by
  induction le with
  | refl => exact h
  | step _ ih => exact ih.weaken

theorem Poly.at_zero (h : Poly 0 p) : p = 0 := by
  generalize hn : 0 = n at h
  induction h with
  | zero => rfl
  | const | mul => cases hn
  | add _ _ h k => simp [h hn,k hn]; rfl

theorem Poly.smul (h : Poly n p) (r : ℝ) : Poly n (fun x => r • p x) := by
  induction h with
  | zero => simp only [smul_zero]; exact .zero _
  | const => exact .const _ _
  | add _ _ h k => simp only [smul_add]; exact .add h k
  | mul l _ h => simp only [smul_comm r (l _)]; exact .mul l h

theorem Poly.sum {ι : Type*} (s : Finset ι) {p : ι → L → ℂ}
    (h : ∀ i ∈ s, Poly n (p i)) : Poly n (fun x => ∑ i ∈ s, p i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero _
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact .add (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

variable [FiniteDimensional ℝ L]

theorem Poly.smooth (h : Poly n p) : ContDiff ℝ ∞ p := by
  induction h with
  | zero | const => exact contDiff_const
  | add _ _ a b => exact a.add b
  | mul l _ a => exact l.toContinuousLinearMap.contDiff.smul a

theorem direction_mul (l : L →ₗ[ℝ] ℝ) (hp : ContDiff ℝ ∞ p) (v x : L) :
    direction v (fun z => l z • p z) x = l x • direction v p x + l v • p x := by
  have der := (l.toContinuousLinearMap.hasFDerivAt (x := x)).smul
    ((hp.differentiable (by simp) x).hasFDerivAt)
  exact congrArg (fun T : L →L[ℝ] ℂ => T v) der.fderiv

omit [FiniteDimensional ℝ L] in
theorem direction_const (v : L) (c : ℂ) : direction v (fun _ => c) = fun _ => 0 := by
  funext x
  rw [direction,fderiv_fun_const]
  rfl

theorem Poly.direction (h : Poly n p) (v : L) : Poly (n-1) (Weak.direction v p) := by
  induction h with
  | zero | const =>
    rw [direction_const]
    exact .zero _
  | @add n p q hp hq a b =>
    have eq (x : L) : Weak.direction v (fun z => p z + q z) x =
        Weak.direction v p x + Weak.direction v q x := by
      exact congrArg (fun T : L →L[ℝ] ℂ => T v)
        (((hp.smooth.differentiable (by simp) x).hasFDerivAt.add
          (hq.smooth.differentiable (by simp) x).hasFDerivAt).fderiv)
    rw [funext eq]
    exact .add a b
  | @mul n l p hp a =>
    rw [funext (direction_mul l hp.smooth v)]
    cases n with
    | zero =>
      rw [show p = fun _ => 0 from hp.at_zero,direction_const]
      simp only [smul_zero,add_zero]
      exact .zero _
    | succ n => exact .add (.mul l a) (hp.smul (l v))

end QINilpotent.PaperII.Weak
