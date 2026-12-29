module

public import QINilpotent.PaperI.GaugeConstant.Restore

/-! Exact simultaneous agreement after right translation of the other gauge by a commutator. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Geometry

universe u
variable {Ω L : Type u} {G H M : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {θ : L →ₗ[ℝ] Values M (Hilbert μ)}
variable [IsTopologicalGroup H] {m : ℕ} (D : CentralFiltration d m)
variable [IsProbabilityMeasure μ]
namespace Cocycle
variable {F : Cocycle μ G d}
variable {x y : Ω → M} {α β : L →ₗ[ℝ] Values M (Hilbert μ)}
    {N J : Submodule ℝ M}
variable [IsTopologicalGroup G] [FiniteDimensional ℝ L] {c : ℕ} (C : CentralFiltration e c)
    (Q : Split D) {Z Y : Change e S d} (h : F.Marked e S Z.θ) (k : F.Marked e S Y.θ)
    (hZ : Realising N Z)
variable {U W : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    {P : ℕ → Space S} (hP : Common e P)
    (Λ : (ℕ → ℝ) →ₗ[ℝ] ℝ) (correct : ∀ t a, Tendsto t atTop (𝓝 a) → Λ t = a)
include k correct

set_option maxHeartbeats 800000 in
theorem Realising.normalise :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    let _ : LieModule.IsNilpotent M M := nilpotence D
    ∀ (I : LieIdeal ℝ M) (_hY : Realising I.toSubmodule Y) (hn : Attains I Z.ψ)
      (V : Piece I (second I) U) (T : Piece (second I) (third I) W) (B : L →ₗ[ℝ] M),
      ((hZ.changed D h Q).mc D C).Matches h.stationary C.smooth hn V T hP Λ B →
      ∃ g ∈ commutator H, ∃ Y' : Change e S d, Y'.θ = Y.θ ∧
        Realises Y'.b (post d g (rep Y.b)) ∧ ∃ (k' : F.Marked e S Y'.θ) (hy : Realising I.toSubmodule Y'),
          ((hy.changed D k' Q).mc D C).Matches h.stationary C.smooth
            ((concentrated_iff D I).mp hy.attained) V T hP Λ B := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  let _ : LieModule.IsNilpotent M M := nilpotence D
  intro _ _ _ I hY hn V T B b
  have hideal : d.ideal I.toSubmodule := fun _ _ h => I.lie_mem h
  obtain ⟨g,hg,hb⟩ := hZ.compare D C Q h k hP Λ correct I hY hn V T B b
  obtain ⟨Y',hθ,hψ,hr,hy⟩ := hY.translate D C Q k hideal hg
  have k' : F.Marked e S Y'.θ := hθ.symm ▸ k
  refine ⟨g,hg,Y',hθ,hr,k',hy,?_⟩
  let z : LayerMap I I Y.ψ Y'.ψ := ⟨(d.Ad g⁻¹).toLinearMap,ExpChart.Ad_ad D.smooth g⁻¹,
    fun hx => Ad_ideal D hideal g⁻¹ hx,fun a => by rw [hψ]; rfl⟩
  have hf := hb.transfer h.stationary C.smooth _ _ V T hP V T Λ z ((hy.changed D k' Q).mc D C)
    ((concentrated_iff D I).mp hy.attained)
  have he : z.map.comp ((d.Ad g).toLinearMap.comp B) = B := by
    apply LinearMap.ext
    intro x
    change d.Ad g⁻¹ (d.Ad g (B x)) = B x
    rw [← d.Ad_mul,inv_mul_cancel,d.Ad_one]
  rwa [he] at hf

end Cocycle

end QINilpotent.PaperI.Scaling
