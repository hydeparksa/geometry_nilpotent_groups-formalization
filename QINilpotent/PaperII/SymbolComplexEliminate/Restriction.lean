module

public import QINilpotent.PaperII.SymbolComplexEliminate.Order

/-! The two nonvanishing tests exclude a complex characteristic pair. -/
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

theorem cupC {C : Vec (Chain L (n+2))} (p : PureC K μ (q+1) δ C) (m : bd H (n+1) C = 0) :
    w (con (n+1) (cov H ξ) C) = 0 := by
  have d := twistC b h l hX p (by
    intro k _ s e r t
    have z : s = q := by omega
    subst s
    rw [initialC h t.deg,Nat.sub_self]
    exact (startC b _).1)
  rw [m,map_zero,map_zero,zero_add,Nat.add_sub_cancel,Nat.sub_self] at d
  by_cases z : con (n+1) (cov H ξ) C = 0
  · rw [z,map_zero]
  obtain ⟨s,e,r⟩ := degree_con H p.deg (coord_cov H ξ) z
  have t : s = q := by omega
  subst s
  rwa [initialC h r,(startC b _).2] at d

theorem zero_on_kernelC (a : NoHigherC K μ n q δ) (u : Eig K.hor μ v') (e₀ : ξ v' = 1)
    (p : PureC K μ j δ B') (d : q ≤ j) (m : bd H n B' = 0) (z : con n (cov H ξ) B' = 0)
    (k : ℕ) (k₀ : (n+1)*(c+1) < j+k) : b.value (j-q) (extC γ B') = 0 := by
  induction k generalizing j B' with
  | zero =>
    have w : B' = 0 := by
      by_contra v
      have := degree_limit H p.deg v
      omega
    rw [w,map_zero,map_zero]
  | succ k ih =>
    have r := letter_first K μ u (fun z => by rw [z,map_zero] at e₀; exact zero_ne_one e₀)
    rw [sub_self] at r
    have r' := p.ins r
    rw [zero_add (δ),zero_add (1:ℕ),Nat.add_comm 1 j] at r'
    have h₀ : δ-δ ∈ K.gaps μ := by rw [sub_self]; exact (K.gaps μ).zero_mem
    have y := twistC b h l hX r' (by
      intro k _ s _ _ t
      exact orderC b h l hX a t (l.loss_gap k h₀))
    have ev := (cov_inc H ξ v').trans e₀
    rw [ih r'.boundary (by omega) (bd_bd H _) (con_bd_ins H ev z m) (by omega),
      zero_add,con_ins_unit ev z,Nat.add_sub_cancel] at y
    exact y

theorem restrictionC (a : NoHigherC K μ n q δ) (u : Eig K.hor μ v') (e₀ : ξ v' = 1)
    (p : PureC K μ q δ B') (m : bd H n B' = 0) (z : con n (cov H ξ) B' = 0) :
    w B' = 0 := by
  have y := zero_on_kernelC b h l hX a u e₀ p le_rfl m z ((n+1)*(c+1)+1) (by omega)
  rwa [initialC h p.deg,Nat.sub_self,(startC b _).2] at y

end SymbolComplex

end QINilpotent.PaperII
