module

public import QINilpotent.PaperI.OrdinaryLayers.Unique

/-! Uniqueness of the extension in the introduction, for the actual first marking. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

universe u
variable {Ω L : Type u} {G H M : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [IsIsometricSMul G G] [Group H] [MetricSpace H] [IsIsometricSMul H H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {θ : L →ₗ[ℝ] Values M (Hilbert μ)}

namespace Cocycle
variable {F : Cocycle μ G d} [IsProbabilityMeasure μ] [IsTopologicalGroup H] {m : ℕ} (D : CentralFiltration d m)
    [FiniteDimensional ℝ L] [IsTopologicalGroup G] {c : ℕ}
    (C : CentralFiltration e c)
    (v : F.Velocity e θ) (r : F.Acts S) (strong : S.Strong)
variable (hS : Stationary S) (hj : F.Joint) (u : Subdivision G) (w : Subdivision H)
    {K R : ℝ} (hf : ∀ᵐ ω ∂μ, QuasiIsometry K R (F.map ω))

include v r strong hS hj u w hf

theorem Velocity.unique_extension (P : Split C) (Q : Split D) :
    ∃! Φ : L →L[ℝ] M, Function.Bijective Φ ∧
      (∀ x y, Φ (P.br 0 x y) = Q.br 0 (Φ x) (Φ y)) ∧
      (∀ i x, Q.pr i (Φ x) = Φ (P.pr i x)) ∧
      ∀ x, Q.project 0 (Φ x) = Q.project 0 (mean μ (θ x)) := by
  obtain ⟨Φ,s,h,_⟩ := v.comparison Q r strong P hS hj u w hf
  refine ⟨Φ,⟨h,s.bracket,s.blocks,fun x => Subtype.ext (s.first x)⟩,?_⟩
  rintro Ψ ⟨_,br,block,first⟩
  apply unique_on_first P Q Ψ Φ br s.bracket
  intro x
  rw [← block,← s.blocks,s.first]
  exact congrArg Subtype.val (first x)

theorem Velocity.rigid_two (D : CentralFiltration d 2) (Q : Split D)
    {P : ℕ → Space S} (hP : Common e P) : Rigidity C Q.ordinary P θ :=
  (v.marked D C r strong hS hj u w hf).step_two C Q.ordinary hP (Q.project_surj 0) D
    (fun x => (Q.first_ker x).mp)

end Cocycle

end QINilpotent.PaperI.Scaling
