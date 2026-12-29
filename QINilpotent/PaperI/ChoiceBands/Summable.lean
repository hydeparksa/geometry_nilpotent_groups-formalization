module

public import QINilpotent.PaperI.ChoiceBands.Variation

/-! Finite variation is a linear condition. Dominated convergence gives the same scalar limit on all cuts. -/
@[expose] public section
namespace QINilpotent.PaperI.Choices
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace

universe u
variable {G : Type*} [Group G] {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Action G E} [CompleteSpace E] {M N : Space S} {x y : E}
variable [TopologicalSpace G] {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {Y : L} {hS : S.Strong}
variable [IsTopologicalGroup G]
namespace Exhaustion
variable (A : Exhaustion e S) {i j : ℕ}
variable {f : Space S → ℝ}

noncomputable def finite : Submodule ℝ (Space S → ℝ) where
  carrier := {f | f ∈ observations e S ∧ Summable (A.variation f)}
  zero_mem' := by
    have hz : (0 : Space S → ℝ) ∈ observations e S := Submodule.zero_mem _
    refine ⟨hz,Summable.of_nonneg_of_le (A.nonneg hz) ?_ summable_zero⟩
    exact fun i => A.upper i fun _ _ => abs_zero.le
  add_mem' := by
    rintro f g ⟨hf,h⟩ ⟨hg,k⟩
    have hm := Submodule.add_mem (observations e S) hf hg
    refine ⟨hm,Summable.of_nonneg_of_le (A.nonneg hm) ?_ (h.add k)⟩
    exact fun i => A.upper i fun _ le =>
      (abs_add_le _ _).trans (add_le_add (A.lower hf le) (A.lower hg le))
  smul_mem' := by
    rintro t f ⟨hf,h⟩
    have hm := Submodule.smul_mem (observations e S) t hf
    refine ⟨hm,Summable.of_nonneg_of_le (A.nonneg hm) ?_ (h.mul_left |t|)⟩
    exact fun i => A.upper i fun _ le =>
      (abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left (A.lower hf le) (abs_nonneg _))

variable (hf : f ∈ A.finite)
include hf

theorem band_summable : Summable (fun i => f (A.band i)) := by
  refine Summable.of_norm_bounded hf.2 fun i => ?_
  rw [Real.norm_eq_abs]
  exact A.lower hf.1 le_rfl

theorem common_limit {P : ℕ → Space S} (hP : Common e P) :
    Tendsto (fun n => f (P n)) atTop (𝓝 (∑' i, f (A.band i))) := by
  have h := tendsto_tsum_of_dominated_convergence hf.2 (A.band_limit hP hf.1)
    (Eventually.of_forall fun n i => by
      rw [Real.norm_eq_abs]
      exact A.lower hf.1 inf_le_left)
  simpa only [fun n => (A.series (hP.cut n) hf.1).tsum_eq] using h

end Exhaustion

end QINilpotent.PaperI.Choices
