module

public import QINilpotent.PaperII.Serre.Lowering

/-! The multidegree of a bracket word records the number of copies of each generator. We use integer coordinates to allow reflections. -/
@[expose] public section
namespace QINilpotent.PaperII.Serre
open Module Set LieAlgebra

variable {K ι L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    {i j k : ι} {x y z : L} {n m : ℕ} {a b : ℤ}
    {A : Datum ι}
    [DecidableEq ι] {d e f : ι → ℤ} {v : ι → L}

def unit (i : ι) : ι → ℤ := Pi.single i 1

@[simp] theorem unit_apply (i j : ι) : unit i j = if j = i then 1 else 0 := by
  simp [unit,Pi.single_apply]

theorem unit_nonneg (i : ι) : 0 ≤ unit i := by
  intro j
  change (0:ℤ) ≤ unit i j
  rw [unit_apply]
  split <;> norm_num

theorem unit_ne (i : ι) : unit i ≠ 0 := by
  intro h
  have t := congrFun h i
  simp at t

inductive Word (v : ι → L) : (ι → ℤ) → L → Prop
  | letter (i : ι) : Word v (unit i) (v i)
  | bracket {d e : ι → ℤ} {x y : L} : Word v d x → Word v e y → Word v (d+e) ⁅x,y⁆

theorem Word.nonneg (w : Word v d x) : 0 ≤ d := by
  induction w with
  | letter i => exact unit_nonneg i
  | bracket _ _ h k => exact add_nonneg h k

theorem Word.occurs (w : Word v d x) : ∃ i, 0 < d i := by
  induction w with
  | letter i => exact ⟨i,by simp⟩
  | bracket _ b h _ =>
    obtain ⟨i,k⟩ := h
    exact ⟨i,add_pos_of_pos_of_nonneg k (b.nonneg i)⟩

theorem Word.nonempty (w : Word v d x) : d ≠ 0 := by
  obtain ⟨i,h⟩ := w.occurs
  exact fun e => h.ne' (congrFun e i)

end QINilpotent.PaperII.Serre
