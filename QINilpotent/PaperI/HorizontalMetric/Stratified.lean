module

public import QINilpotent.PaperI.HorizontalMetric.Metric

/-! The algebraic presentation with its polygon metric is a stratified group in the sense of Paper II. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Filter Topology
open scoped NNReal ContDiff Pointwise

variable {G L V : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L}
    {x y : G} {r s : ℝ}
variable {c : ℕ} [FiniteDimensional ℝ L] [IsTopologicalGroup G]
namespace Presentation
variable (P : Presentation e i c)
variable [FiniteDimensional ℝ V]
open Metric

theorem stratified : let _ := P.metric; Stratified e P.dilations i c := by
  let _ := P.metric
  have le (n : ℕ) : stratum e i n ≤ P.central.stage n := by
    induction n with
    | zero => rw [P.central.start]; exact le_top
    | succ n ih =>
      rw [stratum]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨v,y,hy,rfl⟩
      exact P.central.lower _ (ih hy)
  refine ⟨P.central.smooth,P.injective,fun hr v => P.scale hr v,?_,?_⟩
  · apply P.generate
    · intro v
      exact (le_iSup (stratum e i) 0 : stratum e i 0 ≤ ⨆ j, stratum e i j)
        (mem_first_stratum e i v)
    · intro v y hy
      refine Submodule.iSup_induction _ (motive := fun z => e.ad (i v) z ∈ ⨆ j, stratum e i j)
        hy ?_ (by simp) ?_
      · intro j z hz
        exact (le_iSup (stratum e i) (j+1) : stratum e i (j+1) ≤ ⨆ k, stratum e i k)
          (mem_next_stratum v hz)
      · intro x z hx hz
        rw [map_add]
        exact Submodule.add_mem _ hx hz
  · exact eq_bot_iff.mpr ((le c).trans P.central.stop.le)

theorem dist_lift (v : V) : let _ := P.metric; dist 1 (e.exp (i v)) ≤ ‖v‖ := by
  let _ := P.metric
  change P.length (1⁻¹ * e.exp (i v)) ≤ _
  rw [inv_one,one_mul]
  exact P.length_le (.single e i v)

end Presentation

end QINilpotent.PaperI.Geometry
