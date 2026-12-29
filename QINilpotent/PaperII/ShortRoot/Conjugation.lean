module

public import QINilpotent.PaperII.ShortRoot.Data

/-! The chamber action is orthogonal on the full lowering algebra. Its infinitesimal action preserves each root space. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Koszul RankOne

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B X Y Z : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {D : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {u v w : U} {k n : ℕ}


namespace Parameters
variable (d : Parameters M D α U)

noncomputable def read : (V →L[ℝ] V) →ₗ[ℝ] U :=
  (LinearMap.exists_leftInverse_of_injective d.lower
    (LinearMap.ker_eq_bot.mpr d.injective)).choose

theorem read_lower (u : U) : d.read (d.lower u) = u :=
  LinearMap.congr_fun (LinearMap.exists_leftInverse_of_injective d.lower
    (LinearMap.ker_eq_bot.mpr d.injective)).choose_spec u

theorem lower_read (x : X ∈ lowering M D) : d.lower (d.read X) = X := by
  rw [← d.range] at x
  obtain ⟨u,rfl⟩ := x
  rw [d.read_lower]

noncomputable def change (A : V →L[ℝ] V) : Module.End ℝ U :=
  d.read.comp ((rot A).comp d.lower)

theorem lower_change (a : A ∈ operators (Mstar M D)) (u : U) :
    d.lower (d.change A u) = rot A (d.lower u) := by
  apply d.lower_read
  have t := d.torus.adj_raising d.closed d.polar
    ((mem_Mstar.mp a).2 (d.torus.adj_lowering d.closed d.polar (d.member u)))
  rwa [← rot_adj,ContinuousLinearMap.adjoint_adjoint] at t

theorem isometry (a : A ∈ operators (Mstar M D)) (u v : U) :
    ⟪d.change A u,d.change A v⟫ = ⟪u,v⟫ := by
  rw [← d.inner,← d.inner u v,d.lower_change a,d.lower_change a,
    rot_isometry (mem_Mstar.mp a).1.orthogonal]

theorem inverse (a : A ∈ operators (Mstar M D)) (u : U) :
    d.change (A†) (d.change A u) = u := by
  apply d.injective
  rw [d.lower_change (adj_Mstar a),d.lower_change a,rot_cancel (mem_Mstar.mp a).1.orthogonal]

theorem change_one (u : U) : d.change 1 u = u := by
  change d.read (rot 1 (d.lower u)) = u
  rw [rot_one,d.read_lower]

theorem change_mul (a : A ∈ operators (Mstar M D)) (b : B ∈ operators (Mstar M D)) (u : U) :
    d.change (A*B) u = d.change A (d.change B u) := by
  apply d.injective
  rw [d.lower_change (operators_mul a b),rot_mul,d.lower_change a,d.lower_change b]

theorem change_cont (u : U) : Continuous (fun A => d.change A u) :=
  d.read.toContinuousLinearMap.continuous.comp (rot_cont _)


noncomputable def ad (A : V →L[ℝ] V) : Module.End ℝ U := d.read.comp ((br A).comp d.lower)

theorem lower_ad (a : A ∈ rootSpace M T 0) (u : U) :
    d.lower (d.ad A u) = br A (d.lower u) :=
  d.lower_read (raising_neutral d.closed a (d.member u))

theorem change_deriv (m : A ∈ skewCentraliser M T) (u : U) :
    HasDerivAt (fun t => d.change (flow A t) u) (d.ad A u) 0 := by
  have h := turn_deriv A (d.lower u) 0
  rw [turn_zero] at h
  have t := d.read.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 h
  apply t.congr_of_eventuallyEq
  exact Eventually.of_forall fun s => congrArg d.read
    (rot_flow (d.closed.skew_iff.mp m.2).2 _ s)

end Parameters

end QINilpotent.PaperII.Short
