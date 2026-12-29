module

public import QINilpotent.PaperI.NetLimits.Rebase

/-! The rebased first coordinate of the original map agrees exactly with the increment used in the nets. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

open Scaling
variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {c : ℕ} {C : CentralFiltration e c}
    (P : Split C)
variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart H M} {m : ℕ} {D : CentralFiltration d m}
    (Q : Split D)

attribute [local instance] gradedMetric graded_left
variable {P Q} (Φ : Identification P Q)
    {U : Submodule ℝ (Q.Layer 0)}
    {X W Z : Type*} [Group X] [MetricSpace X] [IsTopologicalGroup X] [IsIsometricSMul X X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {a : ExpChart X W} {i : U →ₗ[ℝ] W} {δ : Dilations X} {n : ℕ}
    {S : Stratified a δ i n} (E : Extension S ((graded Q).stratified.leaf U) Z)
    {ρ : X →* G} (hc : Continuous ρ)
    (mark : ∀ v, Φ.map (P.pr 0 (e.exp.symm (ρ (S.horizontal.lift v)))) = (v.val : Q.Layer 0).val)
    {I : Type*}

attribute [local instance] Submodule.isClosed_of_finiteDimensional homogeneousQuotient isometric_quotient
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : Cocycle μ G d} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {q₂ : W →ₗ[ℝ] Y} {π : Q.Layer 0 →ₗ[ℝ] U} {κ ε : ℝ}

noncomputable def originalMap (F : Cocycle μ G d) (ω : Ω) (b : G) : H := d.exp (F.b b ω)

omit [IsIsometricSMul X X] [IsTopologicalGroup G] [TopologicalSpace G] [IsTopologicalGroup X] in
theorem rebased_output (ω : Ω) (b : G) (r : ℝ) (x : X) :
    readout Q δ ρ r (rebased (originalMap F ω) b) x =
      r • moved (ordinary F (Q.project 0)) ρ ω b (δ.δ r⁻¹ x) := by
  rw [readout,rebased,originalMap,originalMap,← d.neg]
  change r • Q.project 0 (d.product (-F.b b ω,F.b (b * ρ (δ.δ r⁻¹ x)) ω)) = _
  rw [abelian_product D (Q.project 0) Q.ordinary.kill,map_neg,neg_add_eq_sub]
  rfl

end QINilpotent.PaperI.Geometry
