module

public import QINilpotent.PaperI.MotionOver.Pair

/-! Varying the lifts independently detects both residual subspaces. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

universe u
variable {Ω L : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {H : Type*} [LieRing H] [LieAlgebra ℝ H] [FiniteDimensional ℝ H]
    {ψ : L →ₗ[ℝ] Values H (Hilbert μ)}
variable {U : Type*} [AddCommGroup U] [Module ℝ U] {N : LieIdeal ℝ H}
variable (hS : Stationary S) (law : smoothLaw e) (h : MC e S ψ) (hn : Attains N ψ)
variable [FiniteDimensional ℝ U] {W : Type*} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] (V : Piece N (second N) U) (T : Piece (second N) (third N) W)
variable [LieModule.IsNilpotent H H] [FiniteDimensional ℝ L]
    {P : ℕ → Space S} (hP : Common e P)

variable (R : Parallel e (h.rho hS law hn V).rows) (strong : S.Strong)
variable {c : ℕ} (C : CentralFiltration e c) (b : FirstMap e (avg ψ) N)
    (T₀ : Spatial S) (f : Dual ℝ U) (mom : ∀ a l, PolyMoments μ (eta V.p ψ a l))
variable {B : U →ₗ[ℝ] Dual ℝ U} (m : Motion T₀ (b.D C) B)
    (flows : ∀ X ∈ FirstMap.inner (avg ψ) N, m.Along e X (V.p (avg ψ X)))
    (row : ∀ g ∈ b.D C, ∀ l, m.row l g = Scalar.integral e S ((eta V.p ψ).flip l) g)
    {A A' M M' : Submodule ℝ U} {X Y : L} {a : ℝ}
    (le : A ≤ A')
    (kill : ∀ i ∈ residual S ψ V C b A, ∀ j ∈ A ⊔ residual S ψ V C b A', B i j = 0)

include hS law h hn V hP R strong T₀ mom flows row le kill

theorem pair_kill :
    (∀ i ∈ residual S ψ V C b A, ∀ j ∈ A', B i j = 0) ∧
    (∀ i ∈ A, ∀ j ∈ residual S ψ V C b A', B i j = 0) := by
  have rays {X Y : L} := pair_rays (X := X) (Y := Y) hS law h hn V hP R strong C b T₀ mom m flows row le kill
  constructor
  · intro i hi j hj
    obtain ⟨Y,rfl⟩ := b.marking_onto V j
    have hy : Y.val ∈ FirstMap.over (avg ψ) V A' := ⟨Y.property,hj⟩
    exact mem_remaining.mp hi (B.flip (V.p (avg ψ Y.val)))
      (error_gain hS law h hn V hP R strong C b T₀ _ mom fun _ hx => (rays hx hy).1)
  · intro i hi j hj
    rw [m.skew,neg_eq_zero]
    obtain ⟨X,rfl⟩ := b.marking_onto V i
    have hx : X.val ∈ FirstMap.over (avg ψ) V A := ⟨X.property,hi⟩
    exact mem_remaining.mp hj (B.flip (V.p (avg ψ X.val)))
      (error_gain hS law h hn V hP R strong C b T₀ _ mom fun _ hy => (rays hx hy).2)

end QINilpotent.PaperI.Scaling
