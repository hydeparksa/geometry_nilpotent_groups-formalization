module

public import QINilpotent.PaperI.LiftMain.Equiv
public import QINilpotent.PaperI.MarkSmall.First

/-! The same functoriality covers enlargement of the ideal and conjugation by a constant. -/
@[expose] public section
namespace QINilpotent.PaperI.Mark
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace

universe u
variable {Ω L : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {H : Type*} [LieRing H] [LieAlgebra ℝ H] [FiniteDimensional ℝ H]
    {ψ χ : L →ₗ[ℝ] Values H (Hilbert μ)}
variable {U : Type*} [AddCommGroup U] [Module ℝ U] {N : LieIdeal ℝ H}
variable (hS : Stationary S) (law : smoothLaw e) (h : MC e S ψ) (hn : Attains N ψ)
variable [FiniteDimensional ℝ U] {W : Type*} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] (V : Piece N (second N) U) (T : Piece (second N) (third N) W)
variable [LieModule.IsNilpotent H H] [FiniteDimensional ℝ L]
    {P : ℕ → Space S} (hP : Common e P)
variable {I : LieIdeal ℝ H}
    {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]
    {Z : Type*} [AddCommGroup Z] [Module ℝ Z] [FiniteDimensional ℝ Z]
    (R : Piece I (second I) Y) (J : Piece (second I) (third I) Z)

structure LayerMap (N I : LieIdeal ℝ H) (ψ χ : L →ₗ[ℝ] Values H (Hilbert μ)) where
  map : H →ₗ[ℝ] H
  bracket : ∀ x y, map ⁅x,y⁆ = ⁅map x,map y⁆
  mem : ∀ {x}, x ∈ N → map x ∈ I
  velocity : ∀ a, push map (ψ a) = χ a

namespace LayerMap
open LieSubmodule

omit [LieModule.IsNilpotent H H]
noncomputable def inclusion (ψ : L →ₗ[ℝ] Values H (Hilbert μ)) (le : N ≤ I) : LayerMap N I ψ ψ :=
  ⟨LinearMap.id,fun _ _ => rfl,fun hx => le hx,fun _ => rfl⟩

variable (f : LayerMap N I ψ χ)
omit [FiniteDimensional ℝ H] [FiniteDimensional ℝ L] [IsProbabilityMeasure μ] in
theorem on_second {x : H} (hx : x ∈ second N) : f.map x ∈ second I := by
  suffices (second N).toSubmodule ≤ (second I).toSubmodule.comap f.map from this hx
  rw [second,lieIdeal_oper_eq_linear_span',Submodule.span_le]
  rintro _ ⟨u,hu,v,hv,rfl⟩
  change f.map ⁅u,v⁆ ∈ second I
  rw [f.bracket]
  exact lie_mem_lie (f.mem hu) (f.mem hv)

omit [FiniteDimensional ℝ H] [FiniteDimensional ℝ L] [IsProbabilityMeasure μ] in
theorem on_third {x : H} (hx : x ∈ third N) : f.map x ∈ third I := by
  suffices (third N).toSubmodule ≤ (third I).toSubmodule.comap f.map from this hx
  rw [third,lieIdeal_oper_eq_linear_span',Submodule.span_le]
  rintro _ ⟨u,hu,v,hv,rfl⟩
  change f.map ⁅u,v⁆ ∈ third I
  rw [f.bracket]
  exact lie_mem_lie (f.mem hu) (f.on_second hv)

omit [FiniteDimensional ℝ L] in
theorem average (a : L) : f.map (avg ψ a) = avg χ a := by
  rw [avg,avg,LinearMap.comp_apply,LinearMap.comp_apply,← f.velocity,mean_push]

end LayerMap

end QINilpotent.PaperI.Mark
