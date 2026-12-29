module

public import QINilpotent.PaperII.Weak.Contact
public import QINilpotent.PaperII.Weak.Liouville

/-! Paper I §8. In a nilpotent action the vectors killed by some power of one letter form a submodule for all the letters. -/
@[expose] public section
namespace QINilpotent.PaperI.Cones
open Module Set
open PaperII PaperII.FiniteType

variable {M ι : Type*} [AddCommGroup M] [Module ℂ M]
    {A B : End ℂ M} {x y : M} {X : ι → End ℂ M} {d : ℕ}

def Power (A : End ℂ M) (x : M) := ∃ m : ℕ, (A ^ m) x = 0

theorem Power.zero (A : End ℂ M) : Power A 0 := ⟨0,map_zero _⟩

theorem Power.add (u : Power A x) (v : Power A y) : Power A (x + y) := by
  obtain ⟨m,h⟩ := u
  obtain ⟨n,k⟩ := v
  refine ⟨m+n,?_⟩
  rw [map_add,pow_add,mul_apply_eq_comp,mul_apply_eq_comp,k,map_zero,add_zero]
  rw [← mul_apply_eq_comp,← pow_add,add_comm,pow_add,mul_apply_eq_comp,h,map_zero]

theorem Power.of_apply (u : Power A (A x)) : Power A x := by
  obtain ⟨m,h⟩ := u
  exact ⟨m+1,by rw [pow_succ,mul_apply_eq_comp,h]⟩

theorem Power.of_commutator
    (c : ∀ y, Power A y → Power A ((A * B - B * A) y))
    (h : Power A x) : Power A (B x) := by
  obtain ⟨m,h⟩ := h
  induction m generalizing x with
  | zero =>
    rw [pow_zero,one_apply_eq_self] at h
    rw [h,map_zero]
    exact .zero _
  | succ m ih =>
    have a := c x ⟨_,h⟩
    rw [pow_succ,mul_apply_eq_comp] at h
    have v := a.add (ih h)
    rw [LinearMap.sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,sub_add_cancel] at v
    exact v.of_apply

theorem Power.stable (c : central X d) (i j : ι) (h : Power (X i) x) :
    Power (X i) (X j x) := by
  suffices ∀ n ≤ d, ∀ w : Fin (n+1) → ι, ∀ y, Power (X i) y →
      Power (X i) (nested X n w y) from this 0 (Nat.zero_le _) (fun _ => j) x h
  intro n hn
  induction hn using Nat.decreasingInduction with
  | self =>
    intro w y u
    apply Power.of_commutator _ u
    intro z _
    rw [(c i w).eq,sub_self,LinearMap.zero_apply]
    exact .zero _
  | of_succ n _ ih =>
    intro w y u
    apply Power.of_commutator _ u
    rw [← nested_cons]
    exact ih _

end QINilpotent.PaperI.Cones
