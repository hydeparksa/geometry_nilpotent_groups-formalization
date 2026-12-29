module

public import QINilpotent.PaperI.Cones.Displacement
public import QINilpotent.PaperII.Carnot.CommonQuotient

/-! Paper I §8, le:qual. Descend the chosen block to the common
quotient. The third layer survives, so the resulting tensor identity
holds on the original displacement span. -/
@[expose] public section
namespace QINilpotent.PaperI.Cones
open PaperII MeasureTheory Measure NNReal TopologicalSpace Module

universe u v w

variable {G : Type u} {L : Type v} {V : Type w}
    [Group G] [MetricSpace G] [IsTopologicalGroup G] [IsIsometricSMul G G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c) {E : Submodule ℝ V}
    {B : G ≃ G} {K J : ℝ≥0} {a : V →ₗ[ℝ] V} {o : G}

attribute [local instance] Horizontal.normal_I Horizontal.closed_I homogeneousQuotient
  Submodule.isClosed_of_finiteDimensional isometric_quotient

theorem errors_triple
    (hf : LipschitzWith K B) (hi : LipschitzWith J B.symm)
    (one : B 1 = 1) (ha : blockAt H.horizontal B o a) :
    errors H.horizontal B a ≤ H.tensor.comparison (errors H.horizontal B a) := by
  let C := H.tensor.common
  let Q := H.quotient C
  let F := (H.common_cosets hf hi).quotient
  obtain ⟨lf,li,blocks⟩ := H.descends hf hi
  obtain ⟨b,hb,proj⟩ := blocks o a ha
  have based : F 1 = 1 := congrArg (QuotientGroup.mk (s := H.horizontal.I C)) one
  have vanish := displacement_triple Q lf li based hb H.quotient_common
  have sub : errors H.horizontal B a ≤ (displacement Q F b).comap C.mkQ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    change C.mkQ (H.horizontal.p (B x) - a (H.horizontal.p x)) ∈ displacement Q F b
    rw [map_sub,← proj,← H.quotient_projection C,← H.quotient_projection C]
    exact mem_displacement Q (B := F) (a := b) (QuotientGroup.mk x)
  intro x hx y z hz
  have eq := vanish (sub hx) (C.mkQ y) _ (sub hz)
  change Q.tensor.T (C.mkQ x) (C.mkQ y) (C.mkQ z) = 0 at eq
  rw [H.quotient_tensor] at eq
  exact (H.common_triple (E := C) le_rfl _ _ _).mp eq

end QINilpotent.PaperI.Cones
