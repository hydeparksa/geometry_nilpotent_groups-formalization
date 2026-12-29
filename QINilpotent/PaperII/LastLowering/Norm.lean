module

public import QINilpotent.PaperII.LastLowering.Derivative

/-! The lowering norm identity in the quotient model, and the coroot weight of a horizontal bracket word. -/
@[expose] public section
namespace QINilpotent.PaperII.LastLowering
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open WallSpectrum DoubleWall Edge WallVolume WallClass LastCut
open scoped Submodule

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {a : V ≃ₗ[ℝ] V} {A B : L →L[ℝ] L} {n j k s : ℕ} {u v : L} {θ : ℝ}
    {p : Fin s → L} {w : Fin s → ℝ} {N : Submodule ℝ L}
    {b : Volume H μ α 2}
    {U R₀ : V →L[ℝ] V}
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {σ : Action V W} {q : W →ₗ[ℝ] L} {z z' : W}

theorem lowering_norm (ρ : Rep M W) (d : Chamber M Y) (ne : α ≠ 0)
    (a : UnitLowering M α X) (h : ρ.d (coroot α).val z = r • z) :
    ‖ρ.d X z‖^2 = ‖((ρ.d X)†) z‖^2 + r*‖z‖^2 := by
  have t := ρ.d_br d.closed (adj_alg d.closed d.polar a.1.1) a.1.1
  rw [a.sl2 d ne,ρ.d_adj] at t
  have f := apply_br t.symm z
  rw [h] at f
  have e := congrArg (fun w => ⟪w,z⟫) f
  change ⟪((ρ.d X)†) (ρ.d X z),z⟫ = ⟪ρ.d X (((ρ.d X)†) z) + r • z,z⟫ at e
  rw [ContinuousLinearMap.adjoint_inner_left,inner_add_left,real_inner_smul_left,
    ← ContinuousLinearMap.adjoint_inner_right (ρ.d X) (((ρ.d X)†) z) z,
    real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at e
  exact e

namespace Model
variable (m : Model H W) (d : ActivePair (fullGroup H.horizontal) Y μ α)
include d

theorem letter (h : x ∈ hSpace T (μ - (k:ℝ) • α)) :
    (coroot α).val x = (μ (coroot α) - 2*k) • x := by
  rw [mem_hSpace.mp h (coroot α),LinearMap.sub_apply,LinearMap.smul_apply,coroot_value d.ne,
    smul_eq_mul,mul_comm]

theorem eigen (w : WallWord e i μ α n k u) :
    m.infinitesimal (coroot α).val u = (((n+1:ℕ):ℝ) * μ (coroot α) - 2*k) • u := by
  have a := d.torus.le (coroot α).property
  induction w with
  | first hx => rw [m.first a,letter d hx,map_smul,Nat.cast_one,one_mul]
  | @more l n k x u hx _ ih =>
    rw [m.bracket a,letter d hx,ih,map_smul i,map_smul e.ad,smul_apply,map_smul,← add_smul]
    congr 1
    push_cast
    ring

end Model

end QINilpotent.PaperII.LastLowering
