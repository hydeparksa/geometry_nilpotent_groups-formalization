module

public import QINilpotent.PaperI.DetectRays.Stable
public import QINilpotent.PaperI.WordComparison.Stable

/-! The stable contradiction in ordinary coordinates. The lifted ray may be chosen separately for each direction. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric
open Cuts PaperII.Weak

universe u
variable {Ω L : Type u} {G H M : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {θ : L →ₗ[ℝ] Values M (Hilbert μ)}
variable [IsTopologicalGroup H] {m : ℕ} (D : CentralFiltration d m)
variable [IsProbabilityMeasure μ]
variable {F : Cocycle μ G d} (Q : Split D) (r : F.Acts S) {z : Values M (Hilbert μ)}
    (hz : PolyMoments μ (rep z)) (h : (r.change Q hz.all).Marked e S θ)
variable [IsTopologicalGroup G] [FiniteDimensional ℝ L] {c : ℕ} (C : CentralFiltration e c)
    {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    (mom : ∀ t, PolyMoments μ (rep (θ t))) {B : ℕ → Space S} (hB : Common e B)
include h mom C hB

set_option maxHeartbeats 850000 in
theorem no_chords :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (second I) U) (hn : Attains I θ),
      let b := h.firstMap D C I hn
      let E := stable (residual S θ V C b)
      let p := (Q.project 0).comp V.s
      ∀ π : Q.Layer 0 →ₗ[ℝ] Image E p, (∀ v : Image E p, π v.val = v) →
      ∀ l : Dual ℝ (Image E p), (∀ v : Image E p, ∃ Y ∈ FirstMap.inner (avg θ) I,
        Q.project 0 (avg θ Y) = v.val ∧ ChordSmall μ (fun t ω =>
          l (π (ordinary F (Q.project 0) ω (e.exp (t • Y)))))) → l = 0 := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  let _ : LieModule.IsNilpotent M M := nilpotence D
  intro _ _ I V hn b E p π pr l rays
  have mc := h.mc D C
  obtain ⟨R⟩ := Mark.transport C D h.stationary I V mc hn
  let f := l.comp (π.comp (Q.project 0))
  have hk (x y : M) : f (d.ad x y) = 0 := by
    have eq : Q.project 0 (d.ad x y) = 0 := Q.ordinary.kill _ _
    simp [f,eq]
  have lift (X : L) (hx : X ∈ FirstMap.over (avg θ) V E) :
      ∃ Y ∈ FirstMap.inner (avg θ) I, X-Y ∈ series C 1 ∧
        ChordSmall μ (fun t => ⇑(Scalar.integral e S ((fluct.comp θ).flip f) (e.exp (t • Y)))) := by
    let v := Detection.onto E p ⟨V.p (avg θ X),hx.2⟩
    obtain ⟨Y,hy,eq,ch⟩ := rays v
    refine ⟨Y,hy,?_,scalar_chord D Q r hz h f hk (N := I.toSubmodule) (fun _ _ hz => I.lie_mem hz)
      ((Cocycle.concentrated_iff D I).mpr hn) hy ch⟩
    apply (h.first_kernel D C Q _).mp
    change Q.project 0 (avg θ (X-Y)) = 0
    rw [map_sub,map_sub,eq,sub_eq_zero]
    exact (V.descend _ (kill_second (Q.project 0) Q.ordinary.kill I) _ hx.1).symm
  have zero := stable_vanishes h.stationary C.smooth mc hn V hB R h.strong C b h.acts.spatial
    (Cocycle.eta_moments D mom V.p) f hk lift
  apply LinearMap.ext
  intro v
  obtain ⟨u,rfl⟩ := onto_surj E p v
  change l _ = 0
  rw [← pr (Detection.onto E p u)]
  exact zero _ u.property

end QINilpotent.PaperI.Geometry
