module

public import QINilpotent.PaperII.SymbolComplexTest.Criteria

/-! Weight spaces of forms, cycles and the ideal cut out by the highest covector. -/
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

theorem match_row {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    {A : ι → End ℂ E} (g : Spectrum A) {w : Dual ℂ E} (h : RowEig A θ w)
    (S : Submodule ℂ E) (m : ∀ t, ∀ u ∈ S, A t u ∈ S) {x : E} (a : x ∈ S) :
    ∃ y ∈ S, Eig A θ y ∧ w y = w x := by
  let B : ι → End ℂ ℂ := fun t => (θ t : ℂ) • LinearMap.id
  exact g.lift (B := B) w h S m (θ := θ) (y := w x) (fun _ => rfl) a rfl

theorem dc_cycle (H : Stratified e D i c) (h : X' ∈ algebraC (fullGroup H.horizontal))
    (b : B' ∈ (cycles e D n q).baseChange ℂ) :
    dc H (n+1) X' B' ∈ (cycles e D n q).baseChange ℂ := by
  rw [cycle_iffC H,degree_cut H] at b ⊢
  rw [action_bd H h,b.1,map_zero,action_cut H h,b.2]
  exact ⟨rfl,rfl⟩

theorem action_cov (h : RowEig K.hor μ ρ) (t : ι) (C : Vec (Chain L (n+1))) :
    con n (cov H ρ) (K.ch (n+1) t C) = (μ t : ℂ) • con n (cov H ρ) C +
      K.ch n t (con n (cov H ρ) C) := by
  have p : (cov H ρ).comp (dl H (K.axis t)) = (μ t : ℂ) • cov H ρ := by
    apply LinearMap.ext
    intro x
    change ρ (base H.first (dl H (K.axis t) x)) = _
    rw [action_first H (K.in_alg t)]
    exact h t _
  rw [ChamberC.ch,action_con H (K.in_alg t),p,map_smul,LinearMap.smul_apply]

theorem action_row (P : Gauge H n) (h : K.High R θ l) :
    RowEig (K.ch (n+1)) θ (l.comp (base (R.project P))) := by
  intro t C
  rw [LinearMap.comp_apply,ChamberC.ch,action_project H (K.in_alg t)]
  exact h.wt _ _

theorem action_cup (P : Gauge H n) (h : K.High R θ l) (d : K.Highest μ ρ) :
    RowEig (K.ch (n+2)) (μ+θ) ((l.comp (base (R.project P))).comp (con (n+1) (cov H ρ))) := by
  intro t C
  rw [LinearMap.comp_apply,action_cov d.wt,map_add,map_smul,action_row P h t,
    Pi.add_apply,Complex.ofReal_add,add_mul]
  rfl

end SymbolComplex

end QINilpotent.PaperII
