module

public import QINilpotent.PaperII.SymbolComplexEliminate.Evaluate

/-! The elimination argument now takes place in a specified complex Cartan loss region. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolComplex
open SymbolTest Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped TensorProduct RealInnerProductSpace InnerProduct ContDiff

universe uv
variable {G L : Type*} {V : Type uv} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {n j k r q : ℕ}
    {x y : L} {u v : V} {C : Chain L n} {B : Chain L (n+1)}
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {X Y : V →L[ℝ] V}
variable {x' y' : Vec L} {u' v' : Vec V} {C' : Vec (Chain L n)} {B' : Vec (Chain L (n+1))}
    {α : Dual ℂ (Vec L)} {ξ : Dual ℂ (Vec V)}
variable {E J : Type*} [AddCommMonoid E] [Module ℝ E] [Module.Finite ℝ E]
    [AddCommMonoid J] [Module ℝ J] [Module.Finite ℝ J]
    {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {G₀ : Subgroup (V ≃ₗ[ℝ] V)} {u₀ : (V →L[ℝ] V) → End ℝ E}
    {X' Y' : Vec (V →L[ℝ] V)}
variable {ι : Type*} {σ θ κ δ ν μ : ι → ℝ}
variable {K : ChamberC H ι} {ρ : Dual ℂ (Vec V)} {R : Cohomology H n q M}
variable {T : Submodule ℝ (V →L[ℝ] V)} {Y₀ : T} {μ₀ : T →ₗ[ℝ] ℝ}
    {f : SymbolTest.Frame H Y₀ μ₀} {P : Gauge H n} {J₀ : Type*}
    [AddCommGroup J₀] [Module ℂ J₀] [Module ℝ J₀] [IsScalarTower ℝ ℂ J₀]
    {D₀ : L →ₗ[ℝ] End ℂ J₀} {U γ : Chain L (n+1) →ₗ[ℝ] J₀}
    {w : Dual ℂ (Vec (Chain L (n+1)))}
variable (b : Evaluation (D₀.comp i) U (row ξ) (row w)) (h : Normal f D₀ P q U γ)

variable (l : FrameC K μ) (hX : Brackets e D₀)
include b h l hX

theorem orderC (a : NoHigherC K μ n q κ) (p : PureC K μ j δ B')
    (r : κ-δ ∈ K.gaps μ) : extC γ B' ∈ b.order (j-q) := by
  induction j using Nat.strong_induction_on generalizing B' δ with
  | ind j ih =>
    rcases lt_trichotomy j q with y|y|y
    · rw [smallC h y p.deg]
      exact Submodule.zero_mem _
    · subst j
      rw [initialC h p.deg,Nat.sub_self]
      exact (startC b _).1
    rw [fixedC h y.le p.deg]
    obtain ⟨C,c,d⟩ := a.eliminate P p y r
    have z := closedC h.closed l.basis C
    rw [d] at z
    rw [eq_neg_of_add_eq_zero_left z]
    apply Submodule.neg_mem
    apply Submodule.sum_mem
    intro k _
    by_cases v : con (n+1) (l.basis.coord k) C = 0
    · rw [v,map_zero,map_zero]
      exact Submodule.zero_mem _
    obtain ⟨s,e,u⟩ := l.contract k c v
    by_cases t : s < q
    · rw [smallC h t u.deg,map_zero]
      exact Submodule.zero_mem _
    have z := ih s (by omega) u (l.loss_gap k r)
    rw [show j-q = (s-q)+(l.level k+1) by omega]
    exact (layerC b H hX (l.letter k).layer z).1

theorem twistC {C : Vec (Chain L (n+2))} (p : PureC K μ j δ C)
    (t : ∀ k, con (n+1) (l.basis.coord k) C ≠ 0 → ∀ s, j = l.level k+1+s →
      q ≤ s → PureC K μ s (δ-l.loss k) (con (n+1) (l.basis.coord k) C) →
      extC γ (con (n+1) (l.basis.coord k) C) ∈ b.order (s-q)) :
    b.value (j-q) (extC γ (bd H _ C)) +
      b.value (j-1-q) (extC γ (con (n+1) (cov H ξ) C)) = 0 := by
  have eq := congrArg (b.value (j-q)) (closedC h.closed l.basis C)
  rw [map_add,map_zero] at eq
  refine Eq.trans ?_ eq
  congr 1
  rw [con_sum l.basis (cov H ξ),map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul,map_smul]
  by_cases z : con (n+1) (l.basis.coord k) C = 0
  · rw [z,map_zero,map_zero,smul_zero,map_zero,map_zero]
  obtain ⟨s,e,u⟩ := l.contract k p z
  by_cases m : s < q
  · rw [smallC h m u.deg,map_zero,smul_zero,map_zero,map_zero]
  have v := (layerC b H hX (l.letter k).layer (t k z s e (le_of_not_gt m) u)).2
  rw [show j-q = s-q+(l.level k+1) by omega,v,smul_eq_mul]
  by_cases y : l.level k = 0
  · rw [show j-1-q = s-q by omega]
  have h₀ : cov H ξ (l.basis k) = 0 :=
    (congrArg ξ (layer_vertical H y (l.letter k).layer)).trans (map_zero _)
  rw [h₀,zero_mul,zero_mul]

end SymbolComplex

end QINilpotent.PaperII
