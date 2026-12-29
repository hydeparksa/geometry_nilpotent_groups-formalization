module

public import QINilpotent.PaperII.Neutral.Support

/-! Adjoining a line to the supporting subspace. -/
@[expose] public section
namespace QINilpotent.PaperII.Neutral
open Module Forms Homology
open scoped ContDiff

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [FiniteDimensional ℝ L] {m n s : ℕ} {x y : L} {M N P : Submodule ℝ L}
    {C : Chain L n} {u : Fin n → L} {p : Fin s → L}

open Submodule

omit [FiniteDimensional ℝ L] in
theorem chain_neg (C : Chain L n) : -C = (-1 : ℝ) • C := by
  apply ContinuousLinearMap.ext
  intro a
  exact (neg_one_smul ℝ (C a)).symm

theorem part_line (x : L) (M : Submodule ℝ L) (n : ℕ) :
    part (ℝ ∙ x ⊔ M) (n+1) =
      (part M n).map (insertAt n x) ⊔ part M (n+1) := by
  refine le_antisymm ?_ (sup_le ?_ (part_mono le_sup_right _))
  swap
  ·
    intro D hD
    obtain ⟨C,hC,rfl⟩ := mem_map.mp hD
    exact insert_mem (mem_sup_left (mem_span_singleton_self x)) (part_mono le_sup_right _ hC)
  induction n with
  | zero =>
    apply part_step
    intro z hz C _
    obtain ⟨v,hv,y,hy,rfl⟩ := mem_sup.mp hz
    obtain ⟨r,rfl⟩ := mem_span_singleton.mp hv
    have hc : C ∈ part M 0 := by rw [part_zero]; trivial
    rw [insert_add,insert_scale]
    exact add_mem (mem_sup_left (smul_mem _ r (mem_map_of_mem hc))) (mem_sup_right (insert_mem hy hc))
  | succ n ih =>
    apply part_step
    intro z hz C hC
    obtain ⟨v,hv,y,hy,rfl⟩ := mem_sup.mp hz
    obtain ⟨r,rfl⟩ := mem_span_singleton.mp hv
    obtain ⟨B,hB,E,hE,rfl⟩ := mem_sup.mp (ih hC)
    obtain ⟨F,hF,rfl⟩ := mem_map.mp hB
    rw [insert_add,insert_scale,map_add,map_add,insert_twice,zero_add,insert_swap]
    exact add_mem (mem_sup_left (smul_mem _ r (mem_map_of_mem hE)))
      (add_mem (mem_sup_left (by
        have t := ((part M (n+1)).map (insertAt (n+1) x)).smul_mem (-1 : ℝ)
          (mem_map_of_mem (insert_mem hy hF))
        rw [chain_neg]
        exact t))
        (mem_sup_right (insert_mem hy hE)))

end QINilpotent.PaperII.Neutral
