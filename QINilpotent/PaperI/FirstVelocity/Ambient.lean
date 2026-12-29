module

public import QINilpotent.PaperI.FirstVelocity.Generate

/-! The ambient graded isomorphism, dimensions and surjectivity on ordinary abelianisations. -/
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
variable (F : Cocycle μ G d)
variable {F} [IsProbabilityMeasure μ]
variable [IsTopologicalGroup H] {m : ℕ} {D : CentralFiltration d m} (Q : Split D)
    (v : F.Velocity e θ) (r : F.Acts S)
    (strong : S.Strong)
variable [IsTopologicalGroup G] [FiniteDimensional ℝ L] {c : ℕ} {C : CentralFiltration e c}
    (P : Split C)
variable (hS : Stationary S) (hj : F.Joint) (u : Subdivision G) (w : Subdivision H)
    {K R : ℝ} (hf : ∀ᵐ ω ∂μ, QuasiIsometry K R (F.map ω))

include v r strong hS hj u w hf

theorem Velocity.comparison :
    ∃ Φ, F.GradedLimit P Q (marking Q θ) Φ ∧ Function.Bijective Φ ∧
      finrank ℝ L = finrank ℝ M := by
  obtain ⟨Φ,s⟩ := v.scaling Q r strong P hS hj
  exact ⟨Φ,s,s.limit.isomorphism u w hf⟩

include C D in
theorem Velocity.ambient :
    finrank ℝ L = finrank ℝ M ∧ ∀ y, ∃ x, y - mean μ (θ x) ∈ series D 1 := by
  obtain ⟨P⟩ := split_exists C
  obtain ⟨Q⟩ := split_exists D
  obtain ⟨Φ,s,h,dim⟩ := v.comparison Q r strong P hS hj u w hf
  exact ⟨dim,s.first_onto h.2⟩

include C D in
theorem Velocity.on_ordinary {V : Type*} [AddCommGroup V] [Module ℝ V]
    (p : M →ₗ[ℝ] V) (hp : Function.Surjective p) (h : ∀ x y, p (d.ad x y) = 0) :
    finrank ℝ L = finrank ℝ M ∧ Function.Surjective (fun a => p (mean μ (θ a))) := by
  have hh : series D 1 ≤ LinearMap.ker p := by
    rw [series_succ]
    apply Submodule.span_le.mpr
    rintro _ ⟨x,y,_,rfl⟩
    exact h x y
  obtain ⟨dim,onto⟩ := v.ambient (C := C) (D := D) r strong hS hj u w hf
  refine ⟨dim,fun z => ?_⟩
  obtain ⟨y,rfl⟩ := hp z
  obtain ⟨a,ha⟩ := onto y
  have ht := LinearMap.mem_ker.mp (hh ha)
  rw [map_sub,sub_eq_zero] at ht
  exact ⟨a,ht.symm⟩

end Cocycle

end QINilpotent.PaperI.Scaling
