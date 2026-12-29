module

public import QINilpotent.PaperII.RankOne.Data

/-! Orthogonal action on the parameters by conjugation, and its infinitesimal rotations. -/
@[expose] public section
namespace QINilpotent.PaperII.RankOne
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Koszul

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B X Y Z : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {D : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {u v w : U} {k n : ℕ}

namespace Data
variable (d : Data M D α U)

noncomputable def read : (V →L[ℝ] V) →ₗ[ℝ] U :=
  (LinearMap.exists_leftInverse_of_injective d.lower
    (LinearMap.ker_eq_bot.mpr d.injective)).choose

theorem read_lower (u : U) : d.read (d.lower u) = u :=
  LinearMap.congr_fun (LinearMap.exists_leftInverse_of_injective d.lower
    (LinearMap.ker_eq_bot.mpr d.injective)).choose_spec u

theorem lower_read (x : X ∈ rootSpace M T (-α)) : d.lower (d.read X) = X := by
  rw [← d.range] at x
  obtain ⟨u,rfl⟩ := x
  rw [d.read_lower]

noncomputable def change (A : V →L[ℝ] V) : Module.End ℝ U :=
  d.read.comp ((rot A).comp d.lower)

theorem lower_change (a : A ∈ operators (Mstar M D)) (u : U) :
    d.lower (d.change A u) = rot A (d.lower u) := by
  apply d.lower_read
  have t := (mem_Mstar.mp a).1.root d.closed (d.member u)
  have e : (mem_Mstar.mp a).1.twist (-α) = -α :=
    congrArg Neg.neg (d.fixes a)
  rwa [e] at t

theorem isometry (a : A ∈ operators (Mstar M D)) (u v : U) :
    ⟪d.change A u,d.change A v⟫ = ⟪u,v⟫ := by
  rw [← d.inner,← d.inner u v,d.lower_change a,d.lower_change a,dot_apply,dot_apply,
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

theorem rotation_bracket (u v w : U) :
    br (rotation α (d.lower u) (d.lower v)) (d.lower w) = d.lower (spin u v w) := by
  rw [mult_reduced d.toChamber d.ne d.reduced (d.member u) (d.member v) (d.member w),
    d.inner,d.inner,Koszul.spin,map_smul,map_sub,map_smul,map_smul]

theorem change_deriv (u v w : U) :
    HasDerivAt (fun t => d.change (flow (rotation α (d.lower u) (d.lower v)) t) w)
      (spin u v w) 0 := by
  have h := turn_deriv (rotation α (d.lower u) (d.lower v)) (d.lower w) 0
  rw [turn_zero,d.rotation_bracket] at h
  have t := d.read.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 h
  change HasDerivAt _ (d.read (d.lower (spin u v w))) _ at t
  rw [d.read_lower] at t
  apply t.congr_of_eventuallyEq
  exact Eventually.of_forall fun s => congrArg d.read
    (rot_flow (skew_adj d.toChamber d.ne (d.member u) (d.member v)) _ s)

end Data

end QINilpotent.PaperII.RankOne
