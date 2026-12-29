module

public import QINilpotent.PaperII.TableCalculus.Translation

/-! Reflection gives equivalences and positive simple labels force adjacent weights. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Set LieAlgebra
open Serre

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {A : Datum (Option ι)}
    {δ a b : Option ι → ℤ} {u v w : ι → ℤ} {o l : ι} {j k : ℤ}
    {σ : (Option ι → ℤ) → Prop}

omit [Fintype ι] in
theorem offset_shift (δ : Option ι → ℤ) (v : ι → ℤ) (o : ι) :
    offset δ (v - unit o) = offset δ v + unit (some o) := by
  funext i
  cases i with
  | none => simp [unit]
  | some i =>
    simp [unit,Pi.single_apply]
    split <;> ring

namespace Support
variable (t : Support A σ)
include t

theorem flip (h : InternalZero A δ) (o : ι) (v : ι → ℤ) :
    σ (offset δ (flop A o v)) ↔ σ (offset δ v) := by
  rw [← h.commute]
  refine ⟨fun k => ?_,fun k => t.turn k o⟩
  simpa only [reflect_twice] using t.turn k o

theorem via (h : InternalZero A δ) (o : ι) (e : flop A o v = w) :
    σ (offset δ v) ↔ σ (offset δ w) := e ▸ (t.flip h o v).symm

theorem subtract (h : InternalZero A δ) (p : σ (offset δ v)) (m : 0 < projected A o v) :
    σ (offset δ (v - unit o)) := by
  rw [offset_shift]
  exact t.down p (by rw [h.offset_mark]; exact neg_neg_of_pos m)

theorem sub (h : InternalZero A δ) (p : σ (offset δ v)) (o : ι)
    (m : 0 < projected A o v) (e : v - unit o = w) : σ (offset δ w) :=
  e ▸ t.subtract h p m

theorem centre (h : InternalZero A δ) (p : σ (offset δ (unit o))) : σ δ := by
  have g : 0 < projected A o (unit o) := by
    have e : tuple 0 (unit o) = unit (some o) := by
      funext i; cases i <;> simp [unit,Pi.single_apply]
    simp [projected,e,Datum.entry]
  simpa only [sub_self,offset_zero] using t.subtract h p g

end Support

end QINilpotent.PaperII.Higher
