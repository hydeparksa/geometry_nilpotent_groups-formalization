module

public import QINilpotent.PaperI.GaugeConstant.Conjugation

/-! The change of gauge in pr:simultaneous is conjugation by a single element of the commutator subgroup. -/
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
include correct

set_option maxHeartbeats 800000 in
theorem Realising.compare :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    let _ : LieModule.IsNilpotent M M := nilpotence D
    ∀ (I : LieIdeal ℝ M) (hY : Realising I.toSubmodule Y) (hn : Attains I Z.ψ)
      (V : Piece I (second I) U) (T : Piece (second I) (third I) W) (B : L →ₗ[ℝ] M),
      ((hZ.changed D h Q).mc D C).Matches h.stationary C.smooth hn V T hP Λ B →
      ∃ g ∈ commutator H,
        ((hY.changed D k Q).mc D C).Matches h.stationary C.smooth
          ((concentrated_iff D I).mp hY.attained) V T hP Λ ((d.Ad g).toLinearMap.comp B) := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  let _ : LieModule.IsNilpotent M M := nilpotence D
  intro _ _ _ I hY hn V T B b
  have hideal : d.ideal I.toSubmodule := fun _ _ h => I.lie_mem h
  have hs := hZ.twisted D h
  have ht := hY.twisted D k
  have hx := hZ.gauge h
  have hy : Gauge e h.acts.spatial (rep Y.b) := hY.gauge k
  have hα := (concentrated_iff D I).mpr hn
  obtain ⟨g,z,p,hz,ez,hzI,hp,hc⟩ :=
    hs.normalise D h.acts h.stationary hideal hx hy ht hα hY.attained
  have hg := hZ.constant_mem D hY ez hp hc
  have r := hs.link D (ht.post g) hα hz.poly.all ez hzI h.acts h.stationary hp hc I rfl V T
  have mc := (ht.post g).mc D C Q h (gauge_post D hy g)
  have hi := (concentrated_iff D I).mp (hY.attained.conjugate D hideal g)
  obtain ⟨w,hw,match'⟩ := Mark.Relative.offset h.stationary C.smooth _ hn V T hP mc hi Λ correct r b
  obtain ⟨hw',shift⟩ := adjust_second D I T w hw
  let B' := (d.Ad (d.exp (-w))).toLinearMap.comp B
  have h' := match' B' (fun a => (shift _ _ (b a).1).1) (fun a => (shift _ _ (b a).1).2)
  have final := h'.transfer h.stationary C.smooth mc hi V T hP V T Λ
    (restore D g Y.ψ I) ((hY.changed D k Q).mc D C) ((concentrated_iff D I).mp hY.attained)
  refine ⟨g*d.exp (-w),Subgroup.mul_mem _ hg hw',?_⟩
  have he : (d.Ad (g*d.exp (-w))).toLinearMap.comp B = (restore D g Y.ψ I).map.comp B' :=
    LinearMap.ext fun a => d.Ad_mul _ _ _
  rwa [he]

end Cocycle

end QINilpotent.PaperI.Scaling
