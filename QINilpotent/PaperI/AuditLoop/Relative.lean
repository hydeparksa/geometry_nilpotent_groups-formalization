module

public import QINilpotent.PaperI.LoopStrict.Theorem

/-! Paper I §10. Use the actual class of the inner Lie algebra in the loop bound. The term with j adjoints of a derived Y has degree at least j + 2. -/
@[expose] public section
namespace QINilpotent.PaperI.Loops
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {c n : ℕ} (C : CentralFiltration e c)
    {N : Submodule ℝ L} {J : Subgroup G} (m : e.matches J N)
    {X Y : L} {b : ℝ}

theorem source_degree (hX : X ∈ N) (hY : Y ∈ derived e N) (j : ℕ) :
    ∃ z ∈ series (restrict C m) (j+1), (z : N).val = (e.ad X ^ j) Y := by
  induction j with
  | zero =>
    let z : N := ⟨Y,Areas.derived_le C m hY⟩
    exact ⟨z,(restrict_second C m z).mpr hY,by rw [pow_zero]; rfl⟩
  | succ j ih =>
    obtain ⟨z,hz,h⟩ := ih
    refine ⟨_,(intrinsic (restrict C m)).lower (⟨X,hX⟩ : N) hz,?_⟩
    rw [m.restrict_ad,h,pow_succ',mul_apply_eq_comp]

theorem relative_inner (stop : series (restrict C m) (n+2) = ⊥)
    (hX : X ∈ N) (hY : Y ∈ derived e N) (hb : b ≤ 2) :
    Relative e X Y b (drop (ratio n) b) := by
  rw [drop_ratio]
  intro j hj
  have hn : j ≤ n := by
    by_contra! h
    obtain ⟨z,hz,hz'⟩ := source_degree C m hX hY j
    have q : z ∈ series (restrict C m) (n+2) :=
      (intrinsic (restrict C m)).nested (by omega : n+2 ≤ j+1) hz
    rw [stop,Submodule.mem_bot] at q
    apply hj
    rw [sourceTerm,← hz',q,Submodule.coe_zero,smul_zero]
  have h : (j:ℝ) ≤ n := by exact_mod_cast hn
  have h' := mul_le_mul_of_nonneg_left (show (j:ℝ)+2 ≤ (n:ℝ)+2 by linarith)
    (sub_nonneg.mpr hb)
  field_simp
  nlinarith

end QINilpotent.PaperI.Loops
