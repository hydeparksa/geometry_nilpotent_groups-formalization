module

public import QINilpotent.PaperI.FirstVelocity.Scaling

/-! A graded limit is determined on generators. Surjectivity on the first layer suffices. -/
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

namespace Cocycle
variable (F : Cocycle μ G d)
variable {F} [IsProbabilityMeasure μ]
variable [IsTopologicalGroup H] {m : ℕ} {D : CentralFiltration d m} (Q : Split D)
    (v : F.Velocity e θ) (r : F.Acts S)
    (strong : S.Strong)
variable [IsTopologicalGroup G] [FiniteDimensional ℝ L] {c : ℕ} {C : CentralFiltration e c}
    (P : Split C)
variable {P Q} {A : L →ₗ[ℝ] M} {Φ : L →L[ℝ] M} (s : F.GradedLimit P Q A Φ)

include s
omit [IsProbabilityMeasure μ] [FiniteDimensional ℝ L] in

theorem GradedLimit.onto (h : ∀ y, ∃ x, A x = Q.pr 0 y) : Function.Surjective Φ := by
  have hh (y : M) : Q.pr 0 y ∈ LinearMap.range Φ.toLinearMap := by
    obtain ⟨x,hx⟩ := h y
    exact ⟨P.pr 0 x, (s.blocks 0 x).symm.trans ((s.first x).trans hx)⟩
  apply (LinearMap.range_eq_top (f := Φ.toLinearMap)).mp
  apply Q.generate hh
  rintro x _ ⟨b,rfl⟩
  obtain ⟨a,ha⟩ := hh x
  rw [Q.chart_ad,← ha]
  exact ⟨P.br 0 a b,s.bracket a b⟩

omit [IsProbabilityMeasure μ] in
theorem GradedLimit.iso (dim : finrank ℝ L = finrank ℝ M) (h : ∀ y, ∃ x, A x = Q.pr 0 y) :
    Function.Bijective Φ :=
  ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := Φ.toLinearMap)
    dim).mpr (s.onto h),s.onto h⟩

omit [FiniteDimensional ℝ M] [IsProbabilityMeasure μ] [FiniteDimensional ℝ L] in
theorem GradedLimit.ker (hi : Function.Injective Φ) (x : L) :
    A x = 0 ↔ x ∈ series C 1 := by
  rw [← s.first,s.blocks,P.mem_iff]
  constructor
  · intro h i hi'
    have h0 : i = 0 := by omega
    rw [h0]
    exact hi (h.trans (map_zero Φ).symm)
  · intro h
    rw [h 0 (by decide),map_zero]

omit [FiniteDimensional ℝ L] s in
theorem GradedLimit.first_onto (s : F.GradedLimit P Q (marking Q θ) Φ)
    (hs : Function.Surjective Φ) (y : M) :
    ∃ x, y - mean μ (θ x) ∈ series D 1 := by
  obtain ⟨x,rfl⟩ := hs y
  refine ⟨x,(Q.mem_iff 1 _).mpr ?_⟩
  intro i hi
  have h0 : i = 0 := by omega
  rw [h0,map_sub,s.first]
  exact sub_self _

end Cocycle

end QINilpotent.PaperI.Scaling
