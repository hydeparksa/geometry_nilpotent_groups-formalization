module

public import QINilpotent.PaperII.WallSpectrum.Component

/-! A single non-zero time determines the weight in a symmetric torus direction. -/
@[expose] public section
namespace QINilpotent.PaperII.WallSpectrum
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {a : V ≃ₗ[ℝ] V} {A B : L →L[ℝ] L} {n j k s : ℕ} {u v : L} {θ t : ℝ}
    {p : Fin s → L} {w : Fin s → ℝ} {N : Submodule ℝ L}
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {σ : Action V W} {q : W →ₗ[ℝ] L}

theorem flow_derivative {ρ : Rep M W} (hg : ClosedGroup M) (τ : Torus M T)
    {z : W} (ht : t ≠ 0) (h : ρ.act (flow Z.val t) z = Real.exp (t*r) • z) :
    ρ.d Z.val z = r • z := by
  apply ext_inner_left ℝ
  intro v
  have hv : v ∈ ⨆ ν, weight (ρ.axis T) ν := by rw [(ρ.diagonal hg τ).2]; trivial
  refine Submodule.iSup_induction _ (motive := fun v =>
    ⟪v,ρ.d Z.val z⟫ = ⟪v,r • z⟫) hv ?_ (by simp) ?_
  · intro ν y hy
    have e := mem_weight_rep.mp hy Z
    rw [← ContinuousLinearMap.adjoint_inner_left,ρ.symmetric τ Z,e,
      real_inner_smul_left,real_inner_smul_right]
    have a := ContinuousLinearMap.adjoint_inner_left (ρ.act (flow Z.val t)) y z
    rw [← ρ.adj,adj_flow,τ.sym Z.property,h,ρ.eigen hg (τ.le Z.property) e,
      real_inner_smul_left,real_inner_smul_right] at a
    rcases (mul_eq_mul_right_iff.mp a) with eq|zero
    · rw [mul_left_cancel₀ ht (Real.exp_injective eq)]
    · rw [real_inner_comm,zero,mul_zero,mul_zero]
  · intro x y hx hy
    rw [inner_add_left,inner_add_left,hx,hy]

theorem Setting.axis_derivative (d : Setting H Y μ α θ) (h : Words e i c σ q)
    {z : classes H q n j}
    (hz : (representation d.polar h n j).act (axis μ α θ) z =
      Real.exp (value μ α θ j ν) • z) :
    (representation d.polar h n j).d (coroot α).val z = ν (coroot α) • z := by
  let ρ := representation d.polar h n j
  apply flow_derivative d.closed d.torus (t := 1/2) (by norm_num)
  let r := θ - μ (coroot α)/2
  apply smul_right_injective _ (Real.exp_ne_zero ((j:ℝ)*r))
  dsimp only
  rw [smul_smul,← Real.exp_add,show (j:ℝ)*r + 1/2 * ν (coroot α) = value μ α θ j ν by
    unfold r value; ring,← hz,axis,← one_mul (flow _ _),← smul_mul_assoc,
    ρ.product (scalar_blocks H _ (Real.exp_pos _)) (d.closed.line (d.torus.le (coroot α).property) _),
    Face.scalar_class d.polar h (Real.exp_pos _),Real.exp_natCast_mul,one_mul]

end QINilpotent.PaperII.WallSpectrum
