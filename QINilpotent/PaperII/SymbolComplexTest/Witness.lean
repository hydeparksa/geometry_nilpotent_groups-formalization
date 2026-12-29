module

public import QINilpotent.PaperII.SymbolComplexTest.Action

/-! Both tests may be checked on cycles of the precise Cartan weight needed in elimination. -/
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
variable {S : Submodule ℂ (M →ₗ[ℝ] ℂ)} {P : Gauge H n} {l : Dual ℂ (Vec M)}

theorem Restricted.witness (P : Gauge H n) (h : K.High R θ l) (d : K.Highest μ ρ)
    (u : Restricted R ρ l) :
    ∃ B, PureC K μ q (q • μ - θ) B ∧ bd H n B = 0 ∧ con n (cov H ρ) B = 0 ∧
      l (base (R.project P) B) ≠ 0 := by
  obtain ⟨B,e₀,r⟩ := u
  let S := (cycles e D n q).baseChange ℂ ⊓ (con n (cov H ρ)).ker
  have b : sub e D _ _ B ∈ S := ⟨sub_cycle _,e₀⟩
  have m (t) (C) (c : C ∈ S) : K.ch (n+1) t C ∈ S := by
    refine ⟨dc_cycle H (K.in_alg t) c.1,?_⟩
    have z : con n (cov H ρ) C = 0 := c.2
    change con n (cov H ρ) (K.ch (n+1) t C) = 0
    rw [action_cov d.wt t,z,smul_zero,map_zero,add_zero]
  obtain ⟨g⟩ := K.ch_spectrum (n+1)
  obtain ⟨C,c,k,p⟩ := match_row g (action_row P h) S m b
  obtain ⟨j,l⟩ := (cycle_iffC H).mp c.1
  refine ⟨C,⟨l,?_⟩,j,c.2,?_⟩
  · rwa [label,sub_sub_cancel]
  rw [LinearMap.comp_apply,LinearMap.comp_apply,sub_project] at p
  exact p.symm ▸ r

theorem Multiplied.witness (P : Gauge H n) (h : K.High R θ l) (d : K.Highest μ ρ)
    (u : Multiplied R ρ l) :
    ∃ C, PureC K μ (q+1) (q • μ - θ) C ∧ bd H (n+1) C = 0 ∧
      l (base (R.project P) (con (n+1) (cov H ρ) C)) ≠ 0 := by
  obtain ⟨C,B,e,r⟩ := u
  obtain ⟨g⟩ := K.ch_spectrum (n+2)
  obtain ⟨D',c,k,p⟩ := match_row g (action_cup P h d) _ (fun t _ => dc_cycle H (K.in_alg t))
    (sub_cycle C)
  obtain ⟨j,l⟩ := (cycle_iffC H).mp c
  refine ⟨D',⟨l,?_⟩,j,?_⟩
  · rwa [show label (q+1) μ (q • μ - θ) = μ+θ by rw [label,succ_nsmul]; abel]
  simp only [LinearMap.comp_apply,e,sub_project] at p
  exact p.symm ▸ r

end SymbolComplex

end QINilpotent.PaperII
