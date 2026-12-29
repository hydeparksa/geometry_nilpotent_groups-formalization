module

public import QINilpotent.PaperI.TransportPositive.Corner

/-! A trace relation passes to the last surviving power of each infinitesimal action. This algebraic argument avoids passage to a subsequence of rescaled forms. -/
@[expose] public section
namespace QINilpotent.PaperI.Transport
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Detection Scaling Measure Geometry
open Estimates Transfer Areas Powers Traces

variable {U : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
variable {L : Type*} {ρ : L → Module.End ℝ U}
variable {ι : Type*} [Fintype ι] {u : ι → U} {k : ℕ}

theorem Compatible.highest (h : Compatible T ρ)
    (hu : Traces.Condition T u) (a : L)
    (kill : ∀ l > k, ∀ j, (ρ a ^ l) (u j) ∈ radical T) :
    Traces.Condition T (fun j => (ρ a ^ k) (u j)) := by
  intro s hs
  let S := fun n : ℕ => ((-ρ a)^n) s
  let v := fun i : ℕ => fun j => (ρ a ^ i) (u j)
  let f := fun i j n => ∑ b, T.T (v i b) (S n) (v j b)
  have ss (n : ℕ) : S (n+1) = -(ρ a (S n)) := by
    simp only [S,pow_succ',mul_apply_eq_comp,LinearMap.neg_apply]
  have vs (i : ℕ) (j : ι) : v (i+1) j = ρ a (v i j) := by
    simp only [v,pow_succ',mul_apply_eq_comp]
  have mem (n : ℕ) : S n ∈ T.first := by
    induction n with
    | zero => simpa [S] using hs
    | succ n ih =>
      rw [ss]
      exact T.first.neg_mem (h.first _ _ ih)
  have step (i j n : ℕ) : f i j (n+1) = f (i+1) j n + f i (j+1) n := by
    simp only [f,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro b _
    rw [ss,vs,vs,map_neg,LinearMap.neg_apply]
    linarith [h.invariant a (v i b) (S n) (v j b)]
  have vanish (i j n : ℕ) (b : k < i ∨ k < j) : f i j n = 0 := by
    apply Finset.sum_eq_zero
    intro l _
    rw [T.skew]
    rcases b with hi|hj
    · rw [passive_left (mem n) (kill i hi l),neg_zero]
    · rw [passive_right (mem n) (kill j hj l),neg_zero]
  have b : f 0 0 (2*k) = 0 := by
    simpa [f,v] using hu _ (mem (2*k))
  simpa [f,S,v] using last_coefficient f step vanish b

end QINilpotent.PaperI.Transport
