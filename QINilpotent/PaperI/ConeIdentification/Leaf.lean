module

public import QINilpotent.PaperI.ConeIdentification.Iso

/-! The deterministic identification aligns the two cones before restriction to the horizontal subgroup. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Filter Topology
open scoped NNReal ContDiff Pointwise

open Scaling
universe u
variable {L : Type u} {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {c : ℕ} {C : CentralFiltration e c}
    (P : Split C)
variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart H M} {m : ℕ} {D : CentralFiltration d m}
    (Q : Split D)

attribute [local instance] gradedMetric graded_left

namespace Identification
variable {P Q} (Φ : Identification P Q)

open MeasureTheory

noncomputable def ofLimit {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {F : Cocycle μ G d} {A : L →ₗ[ℝ] M} {B : L →L[ℝ] M}
    (h : F.GradedLimit P Q A B) (hb : Function.Bijective B) : Identification P Q where
  map := LinearEquiv.ofBijective B.toLinearMap hb
  prod := h.limit.prod
  first := h.blocks 0

noncomputable def restrictMap (U : Submodule ℝ (Q.Layer 0)) (B : P.Point ≃ Q.Point)
    (x : (graded Q).stratified.horizontal.H U) : Q.Point :=
  B (Φ.symm.hom x.val)

theorem restrict_bound (U : Submodule ℝ (Q.Layer 0)) (A J : ℝ≥0) :
    ∃ B R : ℝ≥0, ∀ b : P.Point ≃ Q.Point, b 1 = 1 →
      LipschitzWith A b → LipschitzWith J b.symm →
      (∀ x, (graded Q).stratified.horizontal.p (Φ.restrictMap U b x) ∈ U) →
      ∃ φ : (graded Q).stratified.horizontal.H U ≃ (graded Q).stratified.horizontal.H U,
        (∀ x, (φ x).val = Φ.restrictMap U b x) ∧ φ 1 = 1 ∧
        LipschitzWith B φ ∧ LipschitzWith R φ.symm := by
  obtain ⟨C,hC⟩ := Φ.lip
  obtain ⟨E,hE⟩ := Φ.symm.lip
  refine ⟨A*E,C*J,fun b hb hl hi hp => ?_⟩
  have ha : LipschitzWith (A*E) (Φ.restrictMap U b) :=
    LipschitzWith.of_dist_le_mul fun x y => (hl.comp hE).dist_le_mul x.val y.val
  have ho : Φ.restrictMap U b 1 = 1 := by simp [restrictMap,hb]
  apply leaf_equiv (graded Q).stratified U ha ho hp
  refine AntilipschitzWith.of_le_mul_dist fun x y => ?_
  have hh := (hC.comp hi).dist_le_mul (Φ.restrictMap U b x) (Φ.restrictMap U b y)
  simp only [Function.comp_apply,restrictMap,b.symm_apply_apply,Φ.inverse] at hh
  exact hh

end Identification

end QINilpotent.PaperI.Geometry
