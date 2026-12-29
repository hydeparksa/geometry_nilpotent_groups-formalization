module

public import QINilpotent.PaperII.SymbolTestElimination.Closed

/-! Iterate the gauge in increasing Carnot degree. The normalised field is
measured entirely by its values on cycles. -/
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

/-- The order-zero columns indexed by all chains. The first projection takes
the Carnot component and the second kills a complement of the cycles. -/
noncomputable def columns (P : Gauge H n) (q : ℕ) (Θ : Chain L (n+1) →ₗ[ℝ] M) :=
  (Θ.comp P.P).comp (cut H _ q)

omit [FiniteDimensional ℝ V] [Module ℂ M] [IsScalarTower ℝ ℂ M] in
theorem columns_value (P : Gauge H n) (b : chainWeight e D q B) :
    columns P q Θ B = Θ (P.P B) := by
  rw [columns,LinearMap.comp_apply,cut_on H b,LinearMap.comp_apply]

structure Normal (f : Frame H Y μ) (X : L →ₗ[ℝ] End ℂ M) (P : Gauge H n)
    (q : ℕ) (U γ : Chain L (n+1) →ₗ[ℝ] M) : Prop where
  closed : ClosedField f X γ
  small : ∀ ⦃j⦄, j < q → ∀ ⦃C⦄, chainWeight e D j C → γ C = 0
  base : ∀ ⦃C⦄, chainWeight e D q C → γ C = U C
  fixed : ∀ ⦃j⦄, q ≤ j → ∀ ⦃C⦄, chainWeight e D j C → γ C = γ (P.P C)

namespace Family

variable (S : Family f X n)

theorem iterate (h : Θ ∈ S.fields) (P : Gauge H n) (q m : ℕ) :
    ∃ γ ∈ S.fields,
      (∀ j < q, ∀ C, chainWeight e D j C → γ C = Θ C) ∧
      (∀ C, chainWeight e D q C → γ C = Θ (P.P C)) ∧
      ∀ j, q ≤ j → j ≤ q+m → ∀ C, chainWeight e D j C → γ C = γ (P.P C) := by
  induction m with
  | zero =>
    obtain ⟨γ,t,a,b⟩ := S.correct h P q
    refine ⟨γ,t,a,b,?_⟩
    intro j i r C w
    have e : j = q := by omega
    subst j
    rw [b _ w,b _ (P.degree w),P.fixes (P.mem C)]
  | succ m ih =>
    obtain ⟨θ,t,a,b,d⟩ := ih
    obtain ⟨γ,l,r,s⟩ := S.correct t P (q+(m+1))
    refine ⟨γ,l,?_,?_,?_⟩
    · intro j h C w
      exact (r j (by omega) _ w).trans (a j h _ w)
    · intro C w
      exact (r q (by omega) _ w).trans (b _ w)
    · intro j i p C w
      rcases p.eq_or_lt with u|u
      · subst j
        rw [s _ w,s _ (P.degree w),P.fixes (P.mem C)]
      rw [r j u C w,r j u _ (P.degree w)]
      exact d j i (by omega) _ w

theorem normalise (h : Θ ∈ S.fields) (P : Gauge H n)
    (l : ∀ j < q, ∀ C, chainWeight e D j C → Θ C = 0) :
    ∃ γ, Normal f X P q (columns P q Θ) γ := by
  obtain ⟨γ,t,a,b,d⟩ := S.iterate h P q ((n+1)*(c+1))
  refine ⟨γ,S.closed t,fun j s C w => (a j s C w).trans (l j s C w),
    fun C w => (b _ w).trans (columns_value P w).symm,?_⟩
  intro j u C w
  by_cases z : C = 0
  · rw [z,map_zero P.P]
  exact d j u ((degree_bound H w z).trans (Nat.le_add_left _ _)) _ w

end Family

end SymbolTest

end QINilpotent.PaperII
