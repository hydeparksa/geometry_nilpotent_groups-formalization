module

public import QINilpotent.PaperI.ExampleJets.Velocity

/-! A single bound for the left derivatives through a given order. The order zero case is the uniform bound on the function. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Heis
open Module Set Filter Topology
open scoped ContDiff
open Paths
open scoped NNReal
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

def Jets : ℕ → ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E], ℝ → (H → E) → Prop
  | 0,_,_,_,a,f => ∀ g, ‖f g‖ ≤ a
  | n+1,_,_,_,a,f => (∀ g, ‖f g‖ ≤ a) ∧ Jets n a (D f)

variable {n : ℕ} {a b : ℝ} {f g : H → E}

theorem Jets.zero : Jets 0 a f ↔ ∀ x, ‖f x‖ ≤ a := Iff.rfl

theorem Jets.succ : Jets (n+1) a f ↔ (∀ x, ‖f x‖ ≤ a) ∧ Jets n a (D f) := Iff.rfl

theorem Jets.value (h : Jets n a f) (x) : ‖f x‖ ≤ a := by
  cases n
  · exact h x
  exact h.1 x

theorem Jets.nonneg (h : Jets n a f) : 0 ≤ a := (norm_nonneg _).trans (h.value 1)

theorem Jets.drop (h : Jets (n+1) a f) : Jets n a f := by
  induction n generalizing E with
  | zero => exact h.1
  | succ n ih => exact ⟨h.1,ih h.2⟩

theorem Jets.mono (h : Jets n a f) (le : a ≤ b) : Jets n b f := by
  induction n generalizing E with
  | zero => exact fun x => (h x).trans le
  | succ n ih => exact ⟨fun x => (h.1 x).trans le,ih h.2⟩

theorem Field.D_add (hf : Field f) (hg : Field g) :
    D (fun x => f x + g x) = fun x => D f x + D g x := by
  funext x
  apply ContinuousLinearMap.ext
  intro v
  exact ((hf.add hg).deriv x v).unique ((hf.deriv x v).add (hg.deriv x v))

theorem Field.D_smul (hf : Field f) (r : ℝ) :
    D (fun x => r • f x) = fun x => r • D f x := by
  funext x
  apply ContinuousLinearMap.ext
  intro v
  exact ((hf.smul r).deriv x v).unique ((hf.deriv x v).const_smul r)

theorem Jets.add (hf : Field f) (hg : Field g) (h : Jets n a f) (k : Jets n b g) :
    Jets n (a+b) (fun x => f x + g x) := by
  have hh (x : H) := (norm_add_le (f x) (g x)).trans (add_le_add (h.value x) (k.value x))
  induction n generalizing E with
  | zero => exact hh
  | succ n ih =>
    refine ⟨hh,?_⟩
    rw [hf.D_add hg]
    exact ih hf.diff hg.diff h.2 k.2 (fun x =>
      (norm_add_le _ _).trans (add_le_add (h.2.value x) (k.2.value x)))

theorem Jets.smul (hf : Field f) (h : Jets n a f) (r : ℝ) :
    Jets n (|r| * a) (fun x => r • f x) := by
  induction n generalizing E with
  | zero =>
    intro x
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (h x) (abs_nonneg _)
  | succ n ih =>
    rw [Jets.succ,hf.D_smul]
    refine ⟨fun x => ?_,ih hf.diff h.2⟩
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (h.value x) (abs_nonneg _)

end QINilpotent.PaperI.Examples.Heis
