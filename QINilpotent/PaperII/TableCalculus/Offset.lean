module

public import QINilpotent.PaperII.TableCalculus.Divisibility

/-! Write a multidegree as the degree of the zero weight minus the internal weight. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Set LieAlgebra
open Serre

variable {ι : Type*}

def tuple (j : ℤ) (v : ι → ℤ) : Option ι → ℤ
  | none => j
  | some i => v i

@[simp] theorem tuple_none (j : ℤ) (v : ι → ℤ) : tuple j v none = j := rfl
@[simp] theorem tuple_some (j : ℤ) (v : ι → ℤ) (i : ι) : tuple j v (some i) = v i := rfl

def offset (δ : Option ι → ℤ) (v : ι → ℤ) := δ - tuple 0 v

@[simp] theorem offset_none (δ : Option ι → ℤ) (v : ι → ℤ) : offset δ v none = δ none :=
  sub_zero _

@[simp] theorem offset_some (δ : Option ι → ℤ) (v : ι → ℤ) (i : ι) :
    offset δ v (some i) = δ (some i) - v i := rfl

@[simp] theorem offset_zero (δ : Option ι → ℤ) : offset δ 0 = δ := by
  funext i; cases i <;> simp

theorem offset_exists {δ a : Option ι → ℤ} (h : a none = δ none) :
    ∃ v, a = offset δ v := by
  refine ⟨fun i => δ (some i) - a (some i),?_⟩
  funext i; cases i <;> simp [h]

theorem offset_injective (δ : Option ι → ℤ) : Function.Injective (offset δ) := by
  intro u v h
  funext i
  exact sub_right_inj.mp (congrFun h (some i) : δ (some i) - u i = δ (some i) - v i)

variable [DecidableEq ι] [Fintype ι] {A : Datum (Option ι)}
    {δ : Option ι → ℤ} {u v : ι → ℤ} {o : ι}

def projected (A : Datum (Option ι)) (o : ι) (v : ι → ℤ) := mark A (some o) (tuple 0 v)

def InternalZero (A : Datum (Option ι)) (δ : Option ι → ℤ) :=
  ∀ o, mark A (some o) δ = 0

theorem InternalZero.offset_mark (h : InternalZero A δ) (o : ι) (v : ι → ℤ) :
    mark A (some o) (offset δ v) = -projected A o v := by
  rw [offset,sub_eq_add_neg,mark_add,mark_neg,h,zero_add]
  rfl

def flop (A : Datum (Option ι)) (o : ι) (v : ι → ℤ) := v - projected A o v • unit o

theorem InternalZero.commute (h : InternalZero A δ) (o : ι) (v : ι → ℤ) :
    reflect A (some o) (offset δ v) = offset δ (flop A o v) := by
  rw [reflect,h.offset_mark,neg_neg]
  funext i
  cases i with
  | none => simp [unit]
  | some i =>
    simp [flop,unit,Pi.single_apply]
    split <;> ring

end QINilpotent.PaperII.Higher
