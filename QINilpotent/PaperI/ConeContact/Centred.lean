module

public import QINilpotent.PaperI.ConeContact.Freeze

/-! The normalised qualitative conclusion. Only the first displacement is taken modulo the common kernel, and the weight-one conclusion holds before quotienting. -/
@[expose] public section
namespace QINilpotent.PaperI.Cones
open Module Set
open PaperII PaperII.Weak PaperII.FiniteType Filter Topology NNReal MeasureTheory Measure

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c) {B : G → G}
    [IsIsometricSMul G G] {ι : Type*} [Finite ι] (f : Flag.Frame H.tensor ι)

attribute [local instance] Submodule.isClosed_of_finiteDimensional

theorem on_ideal [LocallyCompactSpace G] (b : Centred D B) {E : Submodule ℝ V}
    (h : ∀ v ∈ E, ∀ y ∈ H.horizontal.I (ℝ ∙ v), ∀ x,
      offset H.horizontal B (x*y) - offset H.horizontal B x ∈ H.tensor.common) :
    ∀ y ∈ H.horizontal.I E, ∀ x,
      offset H.horizontal B (x*y) - offset H.horizontal B x ∈ H.tensor.common := by
  let C := H.tensor.common
  let g := fun x => C.mkQ (offset H.horizontal B x)
  obtain ⟨_,u⟩ := b.offset_lip H.horizontal
  have lp := C.mkQ.toContinuousLinearMap.lipschitzWith.comp u
  have q (x y : G) : g (x*y) = g x ↔
      offset H.horizontal B (x*y) - offset H.horizontal B x ∈ C := by
    rw [← Submodule.Quotient.mk_eq_zero,← sub_eq_zero]
    exact (map_sub C.mkQ _ _).symm.congr_left
  intro y m x
  apply (q x y).mp
  refine scalar_normal H.triangular (P := H.horizontal) (f := g) lp ?_ m x
  intro v hv r a
  exact (q _ _).mpr (h v hv _ (H.horizontal.mem_I _ (Submodule.mem_span_singleton.mpr ⟨r,rfl⟩)) a)

theorem centred_qualitative (b : Centred D B) (sys : System H B) :
    (∀ x, offset H.horizontal B x ∈ f.layer 1) ∧
    ∀ y ∈ H.horizontal.I (aboveHalf f), ∀ x,
      offset H.horizontal B (x*y) - offset H.horizontal B x ∈ H.tensor.common := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  have : LocallyCompactSpace G := e.exp.symm.isClosedEmbedding.locallyCompactSpace
  let ρ := (haar : Measure G).inv
  exact ⟨first_top H ρ b f sys,on_ideal H b
    (fun _ hv _ hy => upper_normal H ρ b f sys hv hy)⟩

end QINilpotent.PaperI.Cones
