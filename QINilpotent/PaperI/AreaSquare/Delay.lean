module

public import QINilpotent.PaperI.AreaSquare.Basic
public import QINilpotent.PaperI.ListSquare.Shift

/-! A one-step delay may be initialised by any field with polynomial moments. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}


variable {x y : ℕ → Hilbert μ} {u : Hilbert μ}

noncomputable def delay (u : Hilbert μ) (x : ℕ → Hilbert μ) : ℕ → Hilbert μ
  | 0 => u
  | n+1 => x n

theorem delay_zero (u : Hilbert μ) (x : ℕ → Hilbert μ) : delay u x 0 = u := rfl
theorem delay_succ (u : Hilbert μ) (x : ℕ → Hilbert μ) (n : ℕ) : delay u x (n+1) = x n := rfl

theorem Squares.initial (h : PolyMoments μ u) : Squares (fun n => if n = 0 then u else 0) := by
  let B (n : ℕ) (ω : Ω) := if n = 0 then u ω else (0 : ℝ)
  have hh : Square μ B := by
    refine ⟨fun n => ?_,u,h,fun s => ?_⟩
    · by_cases hn : n = 0
      · simpa only [B,ite_eq_left hn] using h.all
      · simp only [B,ite_eq_right hn]
        exact fun _ _ => MemLp.zero
    filter_upwards with ω
    simp only [B,ite_pow,zero_pow (by decide : (2 : ℕ) ≠ 0),Finset.sum_ite_eq']
    split <;> first | exact le_rfl | exact sq_nonneg _
  apply hh.congr
  intro n
  by_cases hn : n = 0
  · simp only [B,ite_eq_left hn]
    exact EventuallyEq.rfl
  · simp only [B,ite_eq_right hn]
    exact (Lp.coeFn_zero _ _ _).symm

theorem Squares.delay (h : Squares x) (hu : PolyMoments μ u) : Squares (Areas.delay u x) := by
  have t : Squares (Areas.delay 0 x) := by
    apply (h.raw.backward 1).congr
    rintro (_|n)
    · simp only [not_le.mpr Nat.one_pos,ite_false,delay_zero]
      exact (Lp.coeFn_zero _ _ _).symm
    · simp only [Nat.succ_sub_one,Nat.succ_le_succ_iff,Nat.zero_le,
        ite_true,delay_succ]
      exact EventuallyEq.rfl
  have eq : Areas.delay u x = fun n => (if n = 0 then u else 0) + Areas.delay 0 x n := by
    funext n
    cases n <;> simp [Areas.delay]
  rw [eq]
  exact (Squares.initial hu).add t

theorem Squares.unshift (h : Squares (fun n => x (n+1))) (h₀ : PolyMoments μ (x 0)) :
    Squares x := by
  convert h.delay h₀ using 1
  funext n
  cases n <;> rfl

end QINilpotent.PaperI.Areas
