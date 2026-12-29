module

public import QINilpotent.PaperI.MarkSmall.Conclusion

/-! The identity gauge and the ordinary two-step case. -/
@[expose] public section
namespace QINilpotent.PaperI.Mark
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {H N V Z : Type*} [Group N] [TopologicalSpace N] [IsTopologicalGroup N]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    {l : ExpChart N H} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ Z]
    [IsProbabilityMeasure μ]
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {S : Action G (Hilbert μ)}
variable (θ : L →ₗ[ℝ] Values H (Hilbert μ))

omit [IsProbabilityMeasure μ] in
theorem rep_zero : rep (0 : Values H (Hilbert μ)) =ᵐ[μ] fun _ => 0 := by
  apply (rep_real _).unique
  intro f
  simp
  exact Lp.coeFn_zero ℝ 2 μ

noncomputable def initial (e : ExpChart G L) (S : Action G (Hilbert μ))
    (l : ExpChart N H) (θ : L →ₗ[ℝ] Values H (Hilbert μ)) : Change e S l where
  b := 0
  d := 0
  θ := θ
  ψ := θ
  log_deriv a _ := Action.HasD.zero a
  gauged a := by
    change Gauged l 0 0 (θ a) (θ a)
    filter_upwards [rep_zero (H := H)] with ω hw
    rw [hw,gauge,neg_zero,l.zero,l.Ad_one,map_zero,add_zero]

omit [FiniteDimensional ℝ H] in
theorem third_top (C : CentralFiltration l 2) :
    let _ := ExpChart.lieRing C.smooth
    let _ := ExpChart.lieAlgebra C.smooth
    third (⊤ : LieIdeal ℝ H) = ⊥ := by
  let _ := ExpChart.lieRing C.smooth
  let _ := ExpChart.lieAlgebra C.smooth
  have hh := lower_le C 2
  rw [C.stop] at hh
  have he : layer H 2 = ⊥ := eq_bot_iff.mpr fun _ hx =>
    (LieSubmodule.mem_bot _).mpr ((Submodule.mem_bot ℝ).mp (hh hx))
  rw [layer,LieModule.lowerCentralSeries_succ,LieModule.lowerCentralSeries_succ,
    LieModule.lowerCentralSeries_zero] at he
  exact he

end QINilpotent.PaperI.Mark
