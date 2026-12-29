module

public import QINilpotent.PaperII.SymbolTestElimination.Normal
public import QINilpotent.PaperII.SymbolTestWeight.Lift

/-! Elimination in one loss region. Contracting a letter decreases the
Carnot degree strictly and can only decrease the loss. Hence no unmeasured
higher component enters the recursion. -/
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
variable {F γ : Chain L (n+1) →ₗ[ℝ] M}
    {χ : Chain L (n+1) →ₗ[ℝ] ℂ}
    (b : Evaluation (X.comp i) F ξ χ) (h : Normal f X P q F γ)

theorem lower_loss (f : Frame H Y μ) (k : Fin (finrank ℝ L))
    (h : κ-δ ∈ cone H Y) : κ-(δ-f.loss k) ∈ cone H Y := by
  rw [sub_sub_eq_add_sub,add_sub_right_comm]
  exact (cone H Y).add_mem h (f.positive k)

include h

theorem Normal.order (g : Generated (fullGroup H.horizontal) Y μ) (hX : Brackets e X)
    (a : NoHigher H Y μ n q κ) (p : Pure H μ j δ B)
    (r : κ-δ ∈ cone H Y) : γ B ∈ b.order (j-q) := by
  induction j using Nat.strong_induction_on generalizing B δ with
  | ind j ih =>
    rcases lt_trichotomy j q with l|l|l
    · rw [h.small l p.1]
      exact Submodule.zero_mem _
    · subst j
      rw [h.base p.1,Nat.sub_self]
      exact (b.start _).1
    rw [h.fixed l.le p.1]
    have t := P.pure g p
    have d := a l r t (Gauge.cycle P B)
    obtain ⟨C,c,w⟩ := lift_boundary g t d
    have z := h.closed C
    rw [w] at z
    rw [eq_neg_of_add_eq_zero_left z]
    apply Submodule.neg_mem
    apply Submodule.sum_mem
    intro k _
    by_cases v : cap (f.dual k) _ C = 0
    · rw [v,map_zero,map_zero]
      exact Submodule.zero_mem _
    obtain ⟨s,e,y⟩ := f.cap_pure k c v
    by_cases m : s < q
    · rw [h.small m y.1,map_zero]
      exact Submodule.zero_mem _
    have z := ih s (by omega) y (lower_loss f k r)
    rw [show j-q = (s-q)+(f.level k+1) by omega]
    exact (b.layer H hX (f.letter k).1 z).1

end SymbolTest

end QINilpotent.PaperII
