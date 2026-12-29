module

public import QINilpotent.PaperII.TableCalculus.Residues

/-! A unique possible maximum in a finite orbit gives transitivity for every invariant predicate. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Set LieAlgebra
open Serre

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {A : Datum (Option ι)}
    {δ a b : Option ι → ℤ} {u v w : ι → ℤ} {o l : ι} {j k : ℤ}
    {σ : (Option ι → ℤ) → Prop}

namespace Table

structure Peak (A : Datum (Option ι)) (R : Finset (ι → ℤ)) (u : ι → ℤ) : Prop where
  mem : u ∈ R
  ascent : ∀ v ∈ R, v ≠ u → ∃ i, projected A i v < 0 ∧ flop A i v ∈ R

namespace Peak
variable {R : Finset (ι → ℤ)} (p : Peak A R u)
include p

theorem reach {P : (ι → ℤ) → Prop} (f : ∀ i w, P w → P (flop A i w)) (h : v ∈ R)
    (k : P v) : P u := by
  classical
  obtain ⟨w,m,b⟩ := Finset.exists_max_image (R.filter P) (fun w => ∑ i, w i)
    ⟨v,Finset.mem_filter.mpr ⟨h,k⟩⟩
  obtain ⟨a,t⟩ := Finset.mem_filter.mp m
  by_cases n : w = u
  · exact n ▸ t
  obtain ⟨i,l,q⟩ := p.ascent w a n
  have g := b _ (Finset.mem_filter.mpr ⟨q,f _ _ t⟩)
  have e : ∑ j, flop A i w j = (∑ j, w j) - projected A i w := by
    simp [flop,unit,Finset.sum_sub_distrib,Pi.single_apply]
  rw [e] at g
  omega

theorem iff (s : Support A σ) (h : InternalZero A δ) (k : v ∈ R) :
    σ (offset δ v) ↔ σ (offset δ u) := by
  refine ⟨p.reach (P := fun w => σ (offset δ w)) (fun i w => (s.flip h i w).mpr) k,?_⟩
  exact fun l => by
    by_contra n
    exact p.reach (P := fun w => ¬ σ (offset δ w))
      (fun i w => mt (s.flip h i w).mp) k n l

theorem all (s : Support A σ) (h : InternalZero A δ) (m : v ∈ R)
    (k : σ (offset δ v)) : ∀ w ∈ R, σ (offset δ w) :=
  fun _ t => (p.iff s h t).mpr ((p.iff s h m).mp k)

end Peak

end Table

end QINilpotent.PaperII.Higher
