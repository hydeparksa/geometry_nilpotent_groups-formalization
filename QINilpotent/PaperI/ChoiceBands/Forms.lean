module

public import QINilpotent.PaperI.ChoiceBands.Bands

/-! Matrix coefficients of a cut, and their behaviour for the strong operator topology. -/
@[expose] public section
namespace QINilpotent.PaperI.Choices
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace

universe u
variable {G : Type*} [Group G] {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Action G E} [CompleteSpace E] {M N : Space S} {x y : E}
variable {f g : Space S → ℝ}

noncomputable def forms (S : Action G E) : Submodule ℝ (Space S → ℝ) :=
  Submodule.span ℝ { f | ∃ x y : E, f = fun M => ⟪M.P x,y⟫ }

theorem matrix (x y : E) : (fun M => ⟪M.P x,y⟫) ∈ forms S :=
  Submodule.subset_span ⟨x,y,rfl⟩

variable (hf : f ∈ forms S)
include hf

theorem form_bound : ∃ K : ℝ, ∀ T, |f T| ≤ K := by
  induction hf using Submodule.span_induction with
  | mem g h =>
    obtain ⟨x,y,rfl⟩ := h
    exact ⟨‖x‖ * ‖y‖,fun T => (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (Threshold.proj_norm T x) (norm_nonneg y))⟩
  | zero => exact ⟨0,fun _ => le_of_eq (abs_zero)⟩
  | add g h _ _ hg hh =>
    obtain ⟨a,ha⟩ := hg
    obtain ⟨b,hb⟩ := hh
    exact ⟨a+b,fun M => (abs_add_le _ _).trans (add_le_add (ha M) (hb M))⟩
  | smul a g _ h =>
    obtain ⟨b,hb⟩ := h
    exact ⟨|a| * b,fun M => (abs_mul _ _).le.trans
      (mul_le_mul_of_nonneg_left (hb M) (abs_nonneg _))⟩

theorem form_limit {P : ℕ → Space S} (h : ∀ x, Tendsto (fun n => (P n).P x) atTop (𝓝 (M.P x))) :
    Tendsto (fun n => f (P n)) atTop (𝓝 (f M)) := by
  induction hf using Submodule.span_induction with
  | mem g h' => obtain ⟨x,y,rfl⟩ := h'; exact (h x).inner tendsto_const_nhds
  | zero => exact tendsto_const_nhds
  | add _ _ _ _ ha hb => exact ha.add hb
  | smul a _ _ hh => exact hh.const_mul a

theorem form_sum {ι : Type*} {s : Finset ι} {R : ι → Space S}
    (h : ∀ x, ∑ i ∈ s, (R i).P x = M.P x) : ∑ i ∈ s, f (R i) = f M := by
  induction hf using Submodule.span_induction with
  | mem g h' => obtain ⟨x,y,rfl⟩ := h'; rw [← sum_inner,h]
  | zero => simp
  | add _ _ _ _ ha hb => simp only [Pi.add_apply,Finset.sum_add_distrib,ha,hb]
  | smul a _ _ hh => simp only [Pi.smul_apply,← Finset.smul_sum,hh]

theorem form_plus (orth : M.W ≤ N.Wᗮ) : f (plus M N) = f M + f N := by
  induction hf using Submodule.span_induction with
  | mem g h' => obtain ⟨x,y,rfl⟩ := h'; simp only [proj_plus orth,inner_add_left]
  | zero => simp
  | add _ _ _ _ ha hb => simp only [Pi.add_apply,ha,hb]; ring
  | smul a _ _ hh => simp only [Pi.smul_apply,hh,smul_add]

end QINilpotent.PaperI.Choices
