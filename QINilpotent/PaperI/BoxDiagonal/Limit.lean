module

public import QINilpotent.PaperI.BoxDiagonal.Column

/-! At each weight the limiting columns are those of a single upper flag automorphism, projected off the common kernel. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c) [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
variable {Z ι : Type*} [AddCommGroup Z] [Module ℝ Z]
    {τ : Triple V Z} (f : Flag.Frame τ ι)
variable {Ω : Type*}
variable (M : Family G V Ω) {H} (U : Substitution H)
variable (Q : Set G) {κ σ d C K R : ℝ} {m n j : ℕ}
variable {f M U Q}
namespace Record
variable (z : ∀ n : ℕ, Record f M U Q κ σ C n)

variable [Fintype ι] [IsIsometricSMul G G] {l : Ultrafilter ℕ}
    (hl : (l : Filter ℕ) ≤ atTop) (models : M.models f H K)
include hl models

theorem column_limit (s : ℚ) :
    ∃ B, FlagIso f B ∧ ∀ j, f.w j = s →
      Tendsto (fun n => (z n).A (f.e j)) (l : Filter ℕ)
        (𝓝 (clean f (piece f s (B (f.e j))))) := by
  by_cases hs : s ∈ levels f
  · let r := fun n => side (z n).r (z n).t s
    have ok (n) : M.range (z n).R (z n).ω (z n).b (r n) := (z n).side_range hs
    have hp : ∀ᶠ n in (l : Filter ℕ), 0 < r n :=
      Eventually.of_forall fun n => (z n).range.hpos.trans_le (ok n).2.1
    obtain ⟨F,_,_,lim⟩ := M.ordinary_limit D (fun n => (z n).ω) (fun n => (z n).b) hp
    obtain ⟨B,hB⟩ := models ((height_large z).mono_left hl) (Eventually.of_forall ok) lim
    refine ⟨B,hB.iso,?_⟩
    intro j hj
    have hh := hB.matching (f.in_layer hj)
    rw [targetBlock,LinearMap.comp_apply,blocks_apply _ _ (f.in_layer hj),
      LinearEquiv.coe_toLinearMap] at hh
    rw [← hh]
    simp only [column,hj]
    exact ((piece f s).continuous_of_finiteDimensional.tendsto _).comp
      (((clean f).continuous_of_finiteDimensional.tendsto _).comp (lim _))
  · exact ⟨_,flag_id f,fun j hj => (hs (hj ▸ mem_levels f j)).elim⟩

end Record

end QINilpotent.PaperI.Geometry
