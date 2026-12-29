module

public import QINilpotent.PaperII.WallSpectrum.Scalars

/-! Recover the full torus weight from Carnot degree and the value on the coroot. -/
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

theorem full_weight {ρ : Rep M W} {z : W} (a : α ≠ 0)
    (perp : ∀ Z : T, α Z = 0 → ρ.d Z.val z = ν Z • z)
    (cor : ρ.d (coroot α).val z = ν (coroot α) • z) : z ∈ weight (ρ.axis T) ν := by
  apply mem_weight_rep.mpr
  intro X
  let t := α X / 2
  have eq : α (X - t • coroot α) = 0 := by
    rw [map_sub,map_smul,smul_eq_mul,coroot_value a]
    unfold t
    ring
  have b := perp _ eq
  rw [Submodule.coe_sub,Submodule.coe_smul_of_tower,map_sub,map_smul,sub_apply,smul_apply,cor,
    map_sub,map_smul,smul_eq_mul,sub_smul,smul_smul] at b
  exact sub_left_inj.mp b

namespace Setting
variable (d : Setting H Y μ α θ)
include d

theorem recover (h : Words e i c σ q) (hc : Homogeneous H (wall e i μ α) j C.val)
    (hv : pushChain (step H μ α θ) _ C.val + (-Real.exp (value μ α θ j (lossWeight μ α j k))) •
      C.val ∈ boundsOn H (wall e i μ α) (n+1)) :
    component h j C ∈ weight ((representation d.polar h n j).axis T) (lossWeight μ α j k) := by
  refine full_weight d.ne ?_ (d.axis_derivative h (component_act d.polar h j C d.member hv))
  intro Z hz
  rw [d.perpendicular h hc hz,lossWeight,LinearMap.sub_apply,LinearMap.smul_apply,
    LinearMap.smul_apply,hz,smul_zero,sub_zero,smul_eq_mul]

theorem fixed_component (h : Words e i c σ q) (hc : FixedClass H Y μ α C.val) (j : ℕ) :
    Fixed (representation d.polar h n j) Y α (component h j C) := by
  intro X b eq
  have a := (mem_K.mp (mem_Mstar.mp b).1.orthogonal).1
  simpa only [one_smul] using component_act d.polar h j C a (r := 1) (hc X b eq)

end Setting

end QINilpotent.PaperII.WallSpectrum
