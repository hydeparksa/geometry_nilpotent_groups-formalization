module

public import QINilpotent.PaperII.SymmetricModel.Isolate

/-! One more projection through a third index isolates a diagonal difference. This treats dimensions three and four without any exception. -/
@[expose] public section
namespace QINilpotent.PaperII.OrthogonalModel
open Module Set LieAlgebra
open Matrix

variable {K I : Type*} [Field K] [DecidableEq I]
    {i j k l : I} {X Y Z : Matrix I I K}
attribute [local instance 100] LieRing.ofAssociativeRing
variable [Fintype I]

theorem third (a : i ≠ j) (d : 3 ≤ Fintype.card I) : ∃ k, i ≠ k ∧ j ≠ k := by
  have t : ({i,j} : Finset I).card < (Finset.univ : Finset I).card := by
    rw [Finset.card_pair a,Finset.card_univ]
    exact d
  obtain ⟨k,_,b⟩ := Finset.exists_mem_notMem_of_card_lt_card t
  exact ⟨k,fun h => b (by simp [h]),fun h => b (by simp [h])⟩

namespace Signs
variable (s : Signs K I) [CharZero K] {N : Submodule K (Matrix I I K)}

theorem diff_of_sym (t : s.Stable N) (a : i ≠ j) (h : s.sym i j ∈ N) :
    diagDiff K i j ∈ N := by
  have b := t _ (s.rot_mem i j) _ h
  rwa [s.rot_sym a,N.smul_mem_iff (mul_ne_zero two_ne_zero (s.σ_ne i j))] at b

theorem second_projection (m : N ≤ s.traceless) (t : s.Stable N)
    (a : i ≠ j) (b : i ≠ k) (c : j ≠ k) {u v : K}
    (h : u • diagDiff K i j + v • s.sym i j ∈ N) (n : u ≠ 0) : diagDiff K i k ∈ N := by
  have q := s.isolate t (m h) h b
  simp [diagDiff,sym,E_apply,a.symm,b,c] at q
  exact (N.smul_mem_iff n).mp q

theorem some_diff (d : 3 ≤ Fintype.card I) (m : N ≤ s.traceless)
    (t : s.Stable N) (b : N ≠ ⊥) : ∃ i j, i ≠ j ∧ diagDiff K i j ∈ N := by
  obtain ⟨X,h,n⟩ := (Submodule.ne_bot_iff _).mp b
  by_cases q : ∀ i j, X i i = X j j
  · have g : ¬ ∀ i j, i ≠ j → X i j = 0 := fun p => n (s.zero_of_entries (m h) q p)
    push Not at g
    obtain ⟨i,j,a,l⟩ := g
    refine ⟨i,j,a,s.diff_of_sym t a ?_⟩
    have e := s.isolate t (m h) h a
    rwa [q i j,sub_self,zero_smul,zero_add,N.smul_mem_iff (mul_ne_zero two_ne_zero l)] at e
  push Not at q
  obtain ⟨i,j,f⟩ := q
  have a : i ≠ j := by rintro rfl; exact f rfl
  obtain ⟨k,b,c⟩ := third a d
  exact ⟨i,k,b,s.second_projection m t a b c (s.isolate t (m h) h a) (sub_ne_zero.mpr f)⟩

end Signs

end QINilpotent.PaperII.OrthogonalModel
