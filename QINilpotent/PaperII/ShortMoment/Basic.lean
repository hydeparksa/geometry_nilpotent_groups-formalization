module

public import QINilpotent.PaperII.Roots.Derived

/-! The trace-dual moment of a pair of vectors. We take the Frobenius dual first and then use transpose stability of the derived algebra. -/
@[expose] public section
namespace QINilpotent.PaperII.Spherical
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {M : Subgroup (V ≃ₗ[ℝ] V)}
    {X Y A B J : V →L[ℝ] V} {u v w z : V} {T : Submodule ℝ (V →L[ℝ] V)}

noncomputable def reading (M : Subgroup (V ≃ₗ[ℝ] V)) (v w : V) :
    Dual ℝ (derived (alg M)) where
  toFun X := ⟪v,X.val w⟫
  map_add' X Y := by
    change ⟪v,X.val w + Y.val w⟫ = _
    rw [inner_add_right]
  map_smul' t X := by
    change ⟪v,t • X.val w⟫ = t * _
    rw [real_inner_smul_right]

noncomputable def moment (M : Subgroup (V ≃ₗ[ℝ] V)) :
    V →ₗ[ℝ] V →ₗ[ℝ] (V →L[ℝ] V) :=
  let T := derived (alg M)
  let F := T.subtype.comp (sharp T).toLinearMap
  LinearMap.mk₂ ℝ (fun v w => F (reading M v w))
    (fun u v w => by rw [← map_add]; congr 1; ext; exact inner_add_left _ _ _)
    (fun t v w => by rw [← map_smul]; congr 1; ext; exact real_inner_smul_left _ _ _)
    (fun v u w => by
      rw [← map_add]; congr 1; ext X
      change ⟪v,X.val (u+w)⟫ = _
      rw [map_add,inner_add_right]; rfl)
    (fun t v w => by
      rw [← map_smul]; congr 1; ext X
      change ⟪v,X.val (t • w)⟫ = _
      rw [map_smul,real_inner_smul_right]; rfl)

theorem moment_mem (M : Subgroup (V ≃ₗ[ℝ] V)) (v w : V) :
    moment M v w ∈ derived (alg M) := (sharp _ (reading M v w)).property

theorem moment_frob (a : X ∈ derived (alg M)) (v w : V) :
    frob (moment M v w) X = ⟪v,X w⟫ :=
  sharp_eq (reading M v w) ⟨X,a⟩

theorem moment_trace (c : ClosedGroup M) (p : PolarGroup M)
    (a : X ∈ derived (alg M)) (v w : V) : tr (moment M v w * X) = ⟪w,X v⟫ := by
  have t := moment_frob ((stable_alg c p).derived_stable a) v w
  rw [frob_eq,← adj_mul,tr_adj,cyclic,ContinuousLinearMap.adjoint_inner_right,
    real_inner_comm] at t
  exact t

end QINilpotent.PaperII.Spherical
