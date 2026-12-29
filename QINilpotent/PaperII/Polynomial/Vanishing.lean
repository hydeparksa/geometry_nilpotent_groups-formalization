module

public import QINilpotent.PaperII.Polynomial.Constant
public import QINilpotent.PaperII.Polynomial.Order

/-! Recursion on the length of a differential word. An ordinary
polynomial of order n is killed by words of length n. -/
@[expose] public section
namespace QINilpotent.PaperII.FiniteType
open Module

variable {ι M : Type*} [AddCommGroup M] [Module ℂ M]
    {X : ι → End ℂ M} {n m : ℕ} {u v : M}

theorem killed.zero (X : ι → End ℂ M) (n : ℕ) : killed X n 0 :=
  fun _ _ => map_zero _

theorem killed.eq_zero (h : killed X 0 u) : u = 0 := h [] rfl

theorem killed.mono (h : killed X n u) (le : n ≤ m) : killed X m u :=
  fun w hw => h.longer w (hw.symm ▸ le)

theorem killed.add (h : killed X n u) (k : killed X n v) : killed X n (u+v) := by
  intro w hw
  rw [map_add,h w hw,k w hw,add_zero]

theorem killed.sub (h : killed X n u) (k : killed X n v) : killed X n (u-v) := by
  intro w hw
  rw [map_sub,h w hw,k w hw,sub_zero]

theorem killed.sum {α : Type*} {f : α → M} (s : Finset α)
    (h : ∀ i ∈ s, killed X n (f i)) : killed X n (∑ i ∈ s, f i) := by
  intro w hw
  rw [map_sum]
  exact Finset.sum_eq_zero (fun i hi => h i hi _ hw)

theorem killed.step (h : killed X (n+1) u) (v : ι) : killed X n (X v u) := by
  intro w hw
  have eq := h (w++[v]) (by simp [hw])
  rw [word_append,mul_apply_eq_comp] at eq
  exact eq

theorem killed.of_step (h : ∀ v, killed X n (X v u)) : killed X (n+1) u := by
  intro w hw
  induction w using List.reverseRecOn with
  | nil => simp at hw
  | append_singleton w v _ =>
    rw [word_append,mul_apply_eq_comp]
    exact h v w (by simpa using hw)

end QINilpotent.PaperII.FiniteType

namespace QINilpotent.PaperII.Weak
open FiniteType MeasureTheory Measure

variable {G L : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {Ω : Set G}
    [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L]
    {ν : Measure L} [IsAddHaarMeasure ν]
    {p : L → ℂ} {n : ℕ} {F : Functional e Ω}

theorem Represents.killedOrd (h : Represents ν F p) (hp : Poly n p) :
    killed (weakOrd e Ω) n F := by
  induction n generalizing p F with
  | zero =>
    have zero : F = 0 := LinearMap.ext fun φ => by rw [h.2,hp.at_zero]; simp
    rw [zero]
    exact killed.zero _ _
  | succ n ih =>
    apply killed.of_step
    intro v
    exact ih (h.partial v) (hp.direction v)

end QINilpotent.PaperII.Weak
