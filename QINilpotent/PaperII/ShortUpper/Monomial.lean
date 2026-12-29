module

public import QINilpotent.PaperII.ShortRows.Calculus

/-! Upper monomials and their weighted filtration. Coefficients are arbitrary functions of a separate parameter, eventually the pair of the horizontal value and the graph parameter. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Complex Stratified
variable {G N M V A : Type*} [Group N] [MetricSpace N] [IsTopologicalGroup N]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart N M} {D : Dilations N} {j : V →ₗ[ℝ] M} {c : ℕ}
    {Q : Stratified e D j c} {w : G → M} {f g : G → ℂ}
    {n k : ℕ} {a : G → A}

noncomputable def letter (Q : Stratified e D j c) (w : G → M) (l : ℕ) (u : M →ₗ[ℝ] ℂ)
    (x : G) := u (Q.layer l (w x))

inductive Upper (Q : Stratified e D j c) (w : G → M) : ℕ → (G → ℂ) → Prop
  | one : Upper Q w 0 (fun _ => 1)
  | cons {n : ℕ} {f : G → ℂ} (l : ℕ) (u : M →ₗ[ℝ] ℂ) :
    Upper Q w n f → Upper Q w (l+1+n) (fun x => letter Q w l u x * f x)

theorem Upper.single (Q : Stratified e D j c) (w : G → M) (l : ℕ) (u : M →ₗ[ℝ] ℂ) :
    Upper Q w (l+1) (letter Q w l u) := by
  simpa only [Nat.add_zero,mul_one] using Upper.cons (Q := Q) (w := w) l u .one

theorem Upper.mul (h : Upper Q w n f) (t : Upper Q w k g) :
    Upper Q w (n+k) (fun x => f x * g x) := by
  induction h with
  | one => simpa only [zero_add,one_mul] using t
  | cons l u _ ih =>
    rw [Nat.add_assoc (l+1)]
    simp only [mul_assoc]
    exact .cons l u ih

variable [MeasurableSpace G] {μ : Measure G}

inductive Expansion (Q : Stratified e D j c) (w : G → M) (a : G → A)
    (μ : Measure G) (n : ℕ) : (G → ℂ) → Prop
  | atom {k : ℕ} {f : G → ℂ} (h : k ≤ n) (b : Upper Q w k f) (t : A → ℂ) :
    Expansion Q w a μ n (fun x => f x * t (a x))
  | add {f g : G → ℂ} : Expansion Q w a μ n f → Expansion Q w a μ n g →
      Expansion Q w a μ n (fun x => f x + g x)
  | congr {f g : G → ℂ} : Expansion Q w a μ n f → f =ᵐ[μ] g → Expansion Q w a μ n g

namespace Expansion

theorem mono (h : Expansion Q w a μ n f) (l : n ≤ k) : Expansion Q w a μ k f := by
  induction h with
  | atom b t r => exact .atom (b.trans l) t r
  | add _ _ p q => exact p.add q
  | congr _ t p => exact p.congr t

theorem coefficient (t : A → ℂ) : Expansion Q w a μ n (fun x => t (a x)) := by
  simpa only [one_mul] using Expansion.atom (Q := Q) (w := w) (a := a) (μ := μ)
    (Nat.zero_le n) .one t

theorem const (r : ℂ) : Expansion Q w a μ n (fun _ => r) := coefficient (fun _ => r)

theorem of_upper (h : Upper Q w n f) : Expansion Q w a μ n f := by
  simpa only [mul_one] using Expansion.atom (a := a) (μ := μ) le_rfl h (fun _ => 1)

theorem mul_atom (h : Expansion Q w a μ n f) {m : ℕ} (p : m ≤ k) (t : Upper Q w m g)
    (b : A → ℂ) : Expansion Q w a μ (n+k) (fun x => f x * (g x * b (a x))) := by
  induction h with
  | @atom l r c d v =>
    simp only [mul_mul_mul_comm (r _) (v _)]
    exact .atom (Nat.add_le_add c p) (d.mul t) (fun x => v x * b x)
  | add _ _ s q =>
    simp only [add_mul]
    exact s.add q
  | congr _ e q => exact q.congr (e.mul EventuallyEq.rfl)

theorem mul (h : Expansion Q w a μ n f) (t : Expansion Q w a μ k g) :
    Expansion Q w a μ (n+k) (fun x => f x * g x) := by
  induction t with
  | atom p b r => exact h.mul_atom p b r
  | add _ _ u v =>
    simp only [mul_add]
    exact u.add v
  | congr _ e q => exact q.congr (EventuallyEq.rfl.mul e)

theorem neg (h : Expansion Q w a μ n f) : Expansion Q w a μ n (fun x => -f x) := by
  simpa only [zero_add,neg_one_mul] using (Expansion.const (n := 0) (-1)).mul h

theorem sub (h : Expansion Q w a μ n f) (t : Expansion Q w a μ n g) :
    Expansion Q w a μ n (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using h.add t.neg

theorem scale (h : Expansion Q w a μ n f) (v : ℂ) :
    Expansion Q w a μ n (fun x => v * f x) := by
  simpa only [zero_add] using (Expansion.const (n := 0) v).mul h

theorem sum {ι : Type*} (s : Finset ι) {x : ι → G → ℂ}
    (h : ∀ i ∈ s, Expansion Q w a μ n (x i)) :
    Expansion Q w a μ n (fun y => ∑ i ∈ s, x i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .const 0
  | @insert i s p ih =>
    simp only [Finset.sum_insert p]
    exact (h i (by simp)).add (ih fun j m => h j (by simp [m]))

end Expansion

end QINilpotent.PaperII.Short
