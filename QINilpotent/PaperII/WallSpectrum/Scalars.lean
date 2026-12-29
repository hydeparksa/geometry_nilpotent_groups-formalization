module

public import QINilpotent.PaperII.WallSpectrum.Flow

/-! Carnot weight modulo boundaries determines every scalar torus direction on the wall. -/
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
    {C : cyclesOn H (wall e i μ α) (n+1)}

def Homogeneous (H : Stratified e D i c) (N : Submodule ℝ L) (j : ℕ) (C : Chain L n) : Prop :=
  ∀ r : ℝ, 0 < r → pushChain (D.linear e r) n C + (-(r^j)) • C ∈ boundsOn H N n

def FixedClass (H : Stratified e D i c) (Y : T) (μ α : T →ₗ[ℝ] ℝ) (C : Chain L n) : Prop :=
  ∀ X, ∀ b : X ∈ operators (Mstar (fullGroup H.horizontal) Y),
    (mem_Mstar.mp b).1.twist α = α →
      pushChain (extend H X) n C + (-1 : ℝ) • C ∈ boundsOn H (wall e i μ α) n

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ V] in
theorem wall_scalar (hz : α Z = 0) : ∀ x ∈ piece μ {α}, Z.val x = μ Z • x := by
  intro x hx
  refine letter_induction (motive := fun v => Z.val v = μ Z • v) hx ?_ (by simp) ?_
  · intro l v hv
    rw [mem_hSpace.mp hv Z,LinearMap.sub_apply,LinearMap.smul_apply,hz,smul_zero,sub_zero]
  · intro u v hu hv
    rw [map_add,hu,hv,smul_add]

theorem component_degree (g : PolarGroup (fullGroup H.horizontal)) (h : Words e i c σ q)
    (hc : Homogeneous H (wall e i μ α) j C.val)
    (nz : component h k C ≠ 0) : k = j := by
  have hp : (0:ℝ) < 2 := by norm_num
  have a := component_act g h k C (scalar_blocks H 2 hp) (r := 2^j)
    (by rw [extend_dilation H hp]; exact hc _ hp)
  rw [Face.scalar_class g h hp] at a
  exact (pow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).injective
    (smul_left_injective ℝ nz a)

theorem Setting.perpendicular (d : Setting H Y μ α θ) (h : Words e i c σ q)
    (hc : Homogeneous H (wall e i μ α) j C.val) (hz : α Z = 0) :
    (representation d.polar h n j).d Z.val (component h j C) =
      ((j:ℝ) * μ Z) • component h j C := by
  have b := d.torus.le Z.property
  apply Face.scalar_derivative (j := j)
  intro t
  apply component_act _ _ _ _ (d.closed.line b t)
  have he : pushChain (extend H (flow Z.val t)) _ C.val =
      pushChain (D.linear e (Real.exp (t * μ Z))) _ C.val := by
    refine part_ext ?_ C.property.1
    intro v hv
    rw [Euler.push_simple,Euler.push_simple]
    exact congrArg Forms.simple (funext fun l => flow_on_leaf H b (wall_scalar hz) t (hv l))
  rw [he]
  exact hc _ (Real.exp_pos _)

end QINilpotent.PaperII.WallSpectrum
