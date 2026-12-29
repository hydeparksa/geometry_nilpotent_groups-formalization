module

public import QINilpotent.PaperII.Neutral.Pile

/-! Injectivity on the chains of a complementary subspace. -/
@[expose] public section
namespace QINilpotent.PaperII.Neutral
open Module Forms Homology
open scoped ContDiff

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [FiniteDimensional ℝ L] {m n s : ℕ} {x y : L} {M N P : Submodule ℝ L}
    {C : Chain L n} {u : Fin n → L} {p : Fin s → L}

open Submodule

noncomputable def frame (p : Fin s → L) := span ℝ (Set.range p)

omit [FiniteDimensional ℝ L] in
theorem frame_mem (p : Fin s → L) (j : Fin s) : p j ∈ frame p :=
  subset_span (Set.mem_range_self j)

omit [FiniteDimensional ℝ L] in
theorem frame_le (h : ∀ j, p j ∈ M) : frame p ≤ M :=
  span_le.mpr (by rintro _ ⟨j,rfl⟩; exact h j)

omit [FiniteDimensional ℝ L] in
theorem frame_tail (p : Fin (s+1) → L) : frame (Fin.tail p) ≤ frame p :=
  frame_le fun j => frame_mem p j.succ

omit [FiniteDimensional ℝ L] in
theorem frame_step (p : Fin (s+1) → L) : frame p = ℝ ∙ p 0 ⊔ frame (Fin.tail p) := by
  refine le_antisymm (frame_le ?_) (sup_le ((span_singleton_le_iff_mem _ _).mpr
    (frame_mem p 0)) (frame_tail p))
  intro j
  cases j using Fin.cases with
  | zero => exact mem_sup_left (mem_span_singleton_self _)
  | succ k => exact mem_sup_right (frame_mem (Fin.tail p) k)

omit [FiniteDimensional ℝ L] in
theorem frame_nil (p : Fin 0 → L) : frame p = ⊥ := bot_unique (frame_le fun j => j.elim0)

omit [FiniteDimensional ℝ L] in
theorem independent_first {p : Fin (s+1) → L} (hp : LinearIndependent ℝ p)
    (hd : Disjoint (frame p) N) : p 0 ∉ frame (Fin.tail p) ⊔ N := by
  intro hi
  obtain ⟨y,hy,z,hz,h⟩ := mem_sup.mp hi
  have he : z ∈ frame p := by
    rw [eq_sub_of_add_eq' h]
    exact (frame p).sub_mem (frame_mem p 0) (frame_tail p hy)
  rw [Submodule.disjoint_def.mp hd z he hz,add_zero] at h
  apply hp.notMem_span 0
  rw [← h]
  refine span_mono ?_ hy
  rintro _ ⟨j,rfl⟩
  exact ⟨j.succ,Fin.succ_ne_zero _,rfl⟩

theorem pile_inj {B : Chain L n} (hp : LinearIndependent ℝ p) (hd : Disjoint (frame p) N)
    (hB : B ∈ part N n) (hC : C ∈ part N n) (eq : pile n p B = pile n p C) : B = C := by
  induction s with
  | zero => exact eq
  | succ s ih =>
    refine ih (p := Fin.tail p) (hp.comp Fin.succ (Fin.succ_injective _))
      (hd.mono_left (frame_tail p)) ?_
    exact insert_inj (independent_first hp hd)
      (pile_mem (fun j => mem_sup_left (frame_mem (Fin.tail p) j)) (part_mono le_sup_right n hB))
      (pile_mem (fun j => mem_sup_left (frame_mem (Fin.tail p) j)) (part_mono le_sup_right n hC)) eq

end QINilpotent.PaperII.Neutral
