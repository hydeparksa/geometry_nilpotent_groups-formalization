module

public import QINilpotent.PaperII.SymbolTestElimination.Order
public import QINilpotent.PaperII.SymbolTestWeight.Coordinates

/-! Evaluation of a closed equation at a horizontal character. In degree q+1
this needs only the columns in degree q. -/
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

include h b

theorem Normal.twist (hX : Brackets e X)
    (η : V →L[ℝ] ℝ) (a : ∀ v, ξ v = η v)
    {C : Chain L (n+2)} (p : Pure H μ j δ C)
    (t : ∀ k, cap (f.dual k) _ C ≠ 0 → ∀ s, j = f.level k+1+s →
      q ≤ s → Pure H μ s (δ-f.loss k) (cap (f.dual k) _ C) →
      γ (cap (f.dual k) _ C) ∈ b.order (s-q)) :
    b.value (j-q) (γ (boundaryMap H _ C)) +
      b.value (j-1-q) (γ (cap (axis H η) _ C)) = 0 := by
  have eq := congrArg (b.value (j-q)) (h.closed C)
  rw [map_add,map_zero] at eq
  refine Eq.trans ?_ eq
  congr 1
  rw [f.cap_sum (axis H η),map_sum,map_sum,lower,map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul,LinearMap.map_smul_of_tower]
  by_cases z : cap (f.dual k) _ C = 0
  · rw [z,map_zero,map_zero,smul_zero,map_zero,map_zero]
  obtain ⟨s,e,y⟩ := f.cap_pure k p z
  by_cases m : s < q
  · rw [h.small m y.1,map_zero,smul_zero,map_zero,map_zero]
  have v := (b.layer H hX (f.letter k).1 (t k z s e (le_of_not_gt m) y)).2
  rw [show j-q = s-q+(f.level k+1) by omega,v,a]
  change η (H.first _) • _ = _ * _
  by_cases u : f.level k = 0
  · rw [show j-1-q = s-q by omega,Complex.real_smul]
  rw [Frame.vertical H u (f.letter k).1,map_zero,zero_smul,Complex.ofReal_zero,zero_mul]

/-- At the first step every input of a surviving bracket-free term is a
column. No assumption on higher cohomology is involved. -/
theorem Normal.cup (hX : Brackets e X)
    (η : V →L[ℝ] ℝ) (a : ∀ v, ξ v = η v)
    {C : Chain L (n+2)} (p : Pure H μ (q+1) δ C) (m : Cycle e C) :
    χ (cap (axis H η) _ C) = 0 := by
  have d := Normal.twist b h hX η a p (by
    intro k _ s e r t
    have z : s = q := by omega
    subst s
    rw [h.base t.1,Nat.sub_self]
    exact (b.start _).1)
  rw [(cycle_iff H).mp m,map_zero,map_zero,zero_add,Nat.add_sub_cancel,Nat.sub_self] at d
  by_cases z : cap (axis H η) _ C = 0
  · rw [z,map_zero]
  have eq (r : ℝ) (hr : 0 < r) :
      (axis H η).comp (D.linear e r) = r^1 • axis H η := by
    apply ContinuousLinearMap.ext
    intro x
    change η (H.first (D.linear e r x)) = r^1 • η (H.first x)
    rw [H.first_scale hr,map_smul,pow_one]
  obtain ⟨s,v,t⟩ := cap_weight H p.1 eq z
  have l : s = q := by omega
  subst s
  rw [h.base t,(b.start _).2] at d
  exact d

end SymbolTest

end QINilpotent.PaperII
