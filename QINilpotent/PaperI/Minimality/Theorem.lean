module

public import QINilpotent.PaperI.Minimality.Least

/-! Minimality in intrinsic first-layer coordinates. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

universe u
variable {Ω L : Type u} {G H M : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {θ : L →ₗ[ℝ] Values M (Hilbert μ)}
variable [IsTopologicalGroup H] {m : ℕ} (D : CentralFiltration d m)
variable [IsProbabilityMeasure μ]
variable [IsTopologicalGroup G] [FiniteDimensional ℝ L] {c : ℕ} (C : CentralFiltration e c)
namespace Cocycle
variable {F : Cocycle μ G d}
variable {x y : Ω → M} {α β : L →ₗ[ℝ] Values M (Hilbert μ)}
    {N J : Submodule ℝ M}
variable (h : F.Marked e S θ) (mom : ∀ a, PolyMoments μ (rep (θ a)))
    (hx : Gauge e h.acts.spatial x) (s : F.Twisted e x α) (hα : Concentrated N α)
    (least : F.Least e S N)
    {U : Type*} [AddCommGroup U] [Module ℝ U] {u : Hilbert μ} (hu : PolyMoments μ u)

include D C h mom hx s hα least hu

theorem Marked.minimality :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (_ : I.toSubmodule = N) (V : Piece I (second I) U)
      (f : Dual ℝ U), f ∈ (actionRange (avg α) V).dualAnnihilator →
      (∀ a, S.HasD e a u (eta V.p α a f)) → f = 0 := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  let _ : LieModule.IsNilpotent M M := nilpotence D
  intro _ _ I hi V f hf hd
  subst N
  obtain ⟨B,hB,_⟩ := h.after_gauge D C hx s
  have b := hB.firstMap D C I ((concentrated_iff D I).mp hα)
  have kill (a : M) (z : M) (hz : z ∈ I.toSubmodule) : (f.comp V.p) (d.ad a z) = 0 := by
    obtain ⟨w,hw⟩ := b.onto a
    have hh : ⁅a - avg α w,z⁆ ∈ second I := by
      rw [← lie_skew]
      exact (second I).neg_mem ((second I).lie_mem hw)
    have he := V.kill _ hh
    rw [sub_lie,map_sub,sub_eq_zero] at he
    change f (V.p ⁅a,z⁆) = 0
    rw [he,← V.act_proj (avg α) w z hz]
    exact (Submodule.mem_dualAnnihilator _).mp hf _
      (le_iSup (fun X => LinearMap.range (V.act (avg α) X)) w (LinearMap.mem_range_self _ _))
  have hz := h.no_primitive D C mom hx s hα least (f.comp V.p) kill hu hd
  apply LinearMap.ext
  intro v
  have he := hz _ (V.mem v)
  rwa [LinearMap.comp_apply,V.inv] at he

end Cocycle

end QINilpotent.PaperI.Scaling
