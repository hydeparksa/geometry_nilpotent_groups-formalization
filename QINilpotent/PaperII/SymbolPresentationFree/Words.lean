module

public import QINilpotent.PaperII.SymbolPresentationFree.Basic

/-! Lie monomials of a fixed bracket length and their spans. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolComplex.Presentation
open scoped TensorProduct

variable {E Y W : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup W] [Module ℂ W]
    {j k n q : ℕ}

inductive Monomial (E : Type*) [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] :
    ℕ → Free E → Prop
  | single (x : E) : Monomial E 1 (generator E x)
  | bracket {m n x y} : Monomial E m x → Monomial E n y → Monomial E (m+n) ⁅x,y⁆

noncomputable def part (E : Type*) [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] (n : ℕ) :=
  Submodule.span ℂ {z | Monomial E n z}

variable {x y : Free E}

theorem Monomial.positive (m : Monomial E n x) : 0 < n := by
  induction m with
  | single => exact Nat.one_pos
  | bracket _ _ h t => omega

theorem Monomial.mem (m : Monomial E n x) : x ∈ part E n := Submodule.subset_span m

theorem part_one (u : E) : generator E u ∈ part E 1 := (Monomial.single _).mem

theorem part_zero (E : Type*) [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] :
    part E 0 = ⊥ := by
  apply eq_bot_iff.mpr
  exact Submodule.span_le.mpr fun _ m => (lt_irrefl _ (Monomial.positive m)).elim

theorem part_induction {motive : Free E → Prop} (m : x ∈ part E n)
    (base : ∀ u, Monomial E n u → motive u) (zero : motive 0)
    (add : ∀ u v, motive u → motive v → motive (u+v))
    (mul : ∀ t : ℂ, ∀ u, motive u → motive (t • u)) : motive x := by
  induction m using Submodule.span_induction with
  | mem u p => exact base u p
  | zero => exact zero
  | add u v _ _ p q => exact add u v p q
  | smul t u _ p => exact mul t u p

theorem part_bracket (a : x ∈ part E j) (b : y ∈ part E k) : ⁅x,y⁆ ∈ part E (j+k) := by
  induction a using Submodule.span_induction with
  | zero => rw [zero_lie];exact Submodule.zero_mem _
  | add u v _ _ p q => rw [add_lie];exact Submodule.add_mem _ p q
  | smul t u _ p => rw [smul_lie];exact Submodule.smul_mem _ _ p
  | mem u h =>
    induction b using Submodule.span_induction with
    | zero => rw [lie_zero];exact Submodule.zero_mem _
    | add z v _ _ p q => rw [lie_add];exact Submodule.add_mem _ p q
    | smul t z _ p => rw [lie_smul];exact Submodule.smul_mem _ _ p
    | mem v t => exact (Monomial.bracket h t).mem

theorem spans (E : Type*) [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] :
    (⨆ n, part E n) = ⊤ := by
  let S := ⨆ n, part E n
  have b (x) (u : x ∈ S) (y) (v : y ∈ S) : ⁅x,y⁆ ∈ S := by
    induction u using Submodule.iSup_induction' _ with
    | zero => rw [zero_lie];exact S.zero_mem
    | add _ _ _ _ p q => rw [add_lie];exact S.add_mem p q
    | mem j x h =>
      induction v using Submodule.iSup_induction' _ with
      | zero => rw [lie_zero];exact S.zero_mem
      | add _ _ _ _ p q => rw [lie_add];exact S.add_mem p q
      | mem k y w => exact (le_iSup (part E) (j+k)) (part_bracket h w)
  apply top_unique
  intro x _
  exact free_induction (motive := fun x => x ∈ S) x
    (fun u => (le_iSup (part E) 1) (part_one u)) S.zero_mem
    (fun _ _ => S.add_mem) (fun t _ => S.smul_mem t) (fun _ _ p q => b _ p _ q)

end SymbolComplex.Presentation

end QINilpotent.PaperII
