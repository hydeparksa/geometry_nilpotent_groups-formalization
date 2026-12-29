module

public import QINilpotent.PaperII.SymbolComplexCap.Select

/-! The projections commute with contraction and compute homogeneous evaluations exactly. -/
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
    {A : L →L[ℝ] L} {X Y : V →L[ℝ] V}
variable {x' y' : Vec L} {u' v' : Vec V} {C' : Vec (Chain L n)} {B' : Vec (Chain L (n+1))}
    {α : Dual ℂ (Vec L)} {ξ : Dual ℂ (Vec V)}
variable {E J : Type*} [AddCommMonoid E] [Module ℝ E] [Module.Finite ℝ E]
    [AddCommMonoid J] [Module ℝ J] [Module.Finite ℝ J]
    {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {G₀ : Subgroup (V ≃ₗ[ℝ] V)} {u₀ : (V →L[ℝ] V) → End ℝ E}
    {X' Y' : Vec (V →L[ℝ] V)}
variable {ι : Type*} {σ θ κ δ ν μ : ι → ℝ}
variable {K : ChamberC H ι} {ρ : Dual ℂ (Vec V)} {R : Cohomology H n q M}
variable {S : Submodule ℂ (M →ₗ[ℝ] ℂ)} {P : Gauge H n} {l : Dual ℂ (Vec M)}
variable {C₀ : Vec (Chain L 0)} {C₁ : Vec (Chain L 1)} {B₂ : Vec (Chain L 2)}
    {C₃ : Vec (Chain L 3)}

theorem piece_cap (h : K.Highest μ ρ) (q : ℕ) (δ : ι → ℝ)
    (C : Vec (Chain L (n+1))) : con n (cov H ρ) (piece K μ (n+1) (q+1) δ C) =
      piece K μ n q δ (con n (cov H ρ) C) := by
  induction C using pureC_induction K μ with
  | zero => simp
  | add x y r t => rw [map_add,map_add,map_add,map_add,r,t]
  | mul t x r => rw [map_smul,map_smul,map_smul,map_smul,r]
  | base j κ C b =>
    by_cases v : (j,κ) = (q+1,δ)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj v
      rw [piece_on b,piece_on (b.cap h)]
    rw [piece_off b v,map_zero]
    by_cases z : con n (cov H ρ) C = 0
    · rw [z,map_zero]
    obtain ⟨s,t,_⟩ := degree_con H b.deg (coord_cov H ρ) z
    rw [add_comm] at t
    subst j
    exact (piece_off (b.cap h) (fun d => v (by obtain ⟨rfl,rfl⟩ := Prod.mk.inj d; rfl))).symm

theorem piece_row (P : Gauge H 1) {R : Cohomology H 1 q M} (h : K.High R θ l)
    (B : Vec (Chain L 2)) : l (base (R.project P) (piece K μ 2 q (q • μ - θ) B)) =
      l (base (R.project P) B) := by
  induction B using pureC_induction K μ with
  | zero => rw [map_zero]
  | add x y r t => rw [map_add,map_add,map_add,map_add,map_add,r,t]
  | mul t x r => rw [map_smul,map_smul,map_smul,map_smul,map_smul,r]
  | base j κ C b =>
    by_cases u : j = q
    · subst j
      by_cases d : κ = q • μ - θ
      · subst κ; rw [piece_on b]
      rw [piece_off b (fun t => d (Prod.mk.inj t).2),map_zero,map_zero]
      by_contra v
      have w := b.wt.pair (action_row P h) (Ne.symm v)
      exact d (by rw [← w,label,sub_sub_cancel])
    rw [piece_off b (fun t => u (Prod.mk.inj t).1),map_zero,map_zero]
    have z : base (R.project P) C = 0 := by
      rw [base_ker]
      exact ⟨SymbolLoss.project_off (degree_iff.mp b.deg).1 u,
        SymbolLoss.project_off (degree_iff.mp b.deg).2 u⟩
    rw [z,map_zero]

end SymbolComplex

end QINilpotent.PaperII
