module

public import QINilpotent.PaperII.SymbolTestElimination.Layer

/-! Closed coefficient families. Gauge changes by exact forms leave a
closed family invariant. We verify this on smooth pullbacks before taking
weak limits. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolTest
open Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β δ κ : T →ₗ[ℝ] ℝ}
    {n j k r q : ℕ} {u v : V} {x y : L} {C : Chain L n} {B : Chain L (n+1)}
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L}
variable {M : Type*} [AddCommGroup M] [Module ℂ M] [Module ℝ M] [IsScalarTower ℝ ℂ M]
    {X : L →ₗ[ℝ] End ℂ M} {ξ : V →ₗ[ℝ] ℂ}
    {R : Type*} [AddCommMonoid R] [Module ℝ R] {U : R →ₗ[ℝ] M} {w : R →ₗ[ℝ] ℂ}
variable {f : Frame H Y μ} {P : Gauge H n} {Θ : Chain L (n+1) →ₗ[ℝ] M}

noncomputable def lower (f : Frame H Y μ) (X : L →ₗ[ℝ] End ℂ M)
    (θ : Chain L n →ₗ[ℝ] M) (C : Chain L (n+1)) :=
  ∑ l, X (f.basis l) (θ (cap (f.dual l) n C))

def ClosedField (f : Frame H Y μ) (X : L →ₗ[ℝ] End ℂ M)
    (θ : Chain L n →ₗ[ℝ] M) :=
  ∀ C, θ (boundaryMap H n C) + lower f X θ C = 0

/-- Only the closure and the possibility of subtracting an exact form
are used in the finite elimination. -/
structure Family (f : Frame H Y μ) (X : L →ₗ[ℝ] End ℂ M) (n : ℕ) where
  fields : Set (Chain L (n+1) →ₗ[ℝ] M)
  closed : ∀ ⦃θ⦄, θ ∈ fields → ClosedField f X θ
  exact_change : ∀ ⦃θ⦄, θ ∈ fields → ∀ J : Chain L n →ₗ[ℝ] Chain L (n+1),
    ∃ γ ∈ fields, ∀ C, γ C = θ C - (θ (J (boundaryMap H n C)) + lower f X (θ.comp J) C)

variable (S : Family f X n)

/-- A single degree of the correction, with all earlier components fixed. -/
theorem Family.correct (h : Θ ∈ S.fields) (P : Gauge H n) (j : ℕ) :
    ∃ γ ∈ S.fields,
      (∀ k < j, ∀ C, chainWeight e D k C → γ C = Θ C) ∧
      ∀ C, chainWeight e D j C → γ C = Θ (P.P C) := by
  obtain ⟨J,t,z⟩ := P.correction j
  obtain ⟨γ,m,r⟩ := S.exact_change h J
  have eq {B : Chain L (n+1)} {k} (d : k ≤ j) (b : chainWeight e D k B) :
      γ B = Θ B - Θ (J (boundaryMap H n B)) := by
    have l : lower f X (Θ.comp J) B = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [LinearMap.comp_apply]
      by_cases a : cap (f.dual i) n B = 0
      · rw [a,map_zero,map_zero,map_zero]
      obtain ⟨s,w,p⟩ := cap_weight H b (f.dual_scale i) a
      rw [z s (by omega) _ p,map_zero,map_zero]
    rw [r,l,add_zero]
  refine ⟨γ,m,?_,?_⟩
  · intro k d C b
    rw [eq d.le b,z _ d.ne _ (boundary_weight H b),map_zero,sub_zero]
  · intro C b
    have a : C = P.P C + J (boundaryMap H n C) := by
      rw [t C b]
      exact ContinuousLinearMap.ext fun v => (add_sub_cancel _ _).symm
    rw [eq le_rfl b,sub_eq_iff_eq_add,← map_add,← a]

end SymbolTest

end QINilpotent.PaperII
