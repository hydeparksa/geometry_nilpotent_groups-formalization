module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.LocallyConvex.Separation

/-! The directions parallel to a convex face form a vector space.
A point of the polytope differing from a point of the face by one
of these directions already belongs to the face. -/
@[expose] public section
namespace QINilpotent.PaperII.Face
open Module Set

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {A P : Set E} {x y : E}

def ParallelTo (P : Set E) (x : E) : Prop :=
  ∃ (a b : E) (r : ℝ), a ∈ P ∧ b ∈ P ∧ 0 < r ∧ x = r • (a-b)

theorem parallel_zero (k : P.Nonempty) : ParallelTo P 0 := by
  obtain ⟨p,hp⟩ := k
  exact ⟨p,p,1,hp,hp,one_pos,by simp⟩

theorem parallel_add (h : Convex ℝ P) (a : ParallelTo P x) (b : ParallelTo P y) :
    ParallelTo P (x+y) := by
  obtain ⟨p,q,r,hp,hq,hr,rfl⟩ := a
  obtain ⟨v,w,s,hv,hw,hs,rfl⟩ := b
  have t := add_pos hr hs
  have u := div_nonneg hr.le t.le
  have z := div_nonneg hs.le t.le
  have e : r/(r+s) + s/(r+s) = 1 := by rw [← add_div,div_self t.ne']
  refine ⟨_,_,r+s,h hp hv u z e,h hq hw u z e,t,?_⟩
  simp only [smul_sub,smul_add,smul_smul,mul_div_cancel₀ _ t.ne']
  abel

theorem parallel_smul (k : P.Nonempty) (a : ParallelTo P x) (r : ℝ) :
    ParallelTo P (r • x) := by
  obtain ⟨p,q,t,hp,hq,ht,rfl⟩ := a
  rcases lt_trichotomy r 0 with d|d|d
  · exact ⟨q,p,(-r)*t,hq,hp,mul_pos (neg_pos.mpr d) ht,by
      rw [smul_smul,neg_mul,neg_smul,← smul_neg,neg_sub]⟩
  · rw [d,zero_smul]; exact parallel_zero k
  · exact ⟨p,q,r*t,hp,hq,mul_pos d ht,smul_smul _ _ _⟩

def directions (h : Convex ℝ P) (k : P.Nonempty) : Submodule ℝ E where
  carrier := {x | ParallelTo P x}
  zero_mem' := parallel_zero k
  add_mem' := parallel_add h
  smul_mem' r _ a := parallel_smul k a r

theorem extreme_parallel (h : Convex ℝ P) (e : IsExtreme ℝ A P)
    (hx : x ∈ A) (hy : y ∈ P) (d : ParallelTo P (x-y)) : x ∈ P := by
  obtain ⟨p,q,r,hp,hq,hr,g⟩ := d
  have t := add_pos one_pos hr
  have a := div_pos one_pos t
  have b := div_pos hr t
  have z : 1/(1+r) + r/(1+r) = 1 := by rw [← add_div,div_self t.ne']
  apply e.left_mem_of_mem_openSegment hx (e.subset hq) (h hy hp a.le b.le z)
  refine ⟨_,_,a,b,z,?_⟩
  rw [show x = r • (p-q) + y from eq_add_of_sub_eq g,smul_add,smul_smul,
    div_mul_eq_mul_div,one_mul,smul_sub]
  abel

end QINilpotent.PaperII.Face
