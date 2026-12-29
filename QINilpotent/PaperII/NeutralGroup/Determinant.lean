module

public import QINilpotent.PaperII.NeutralGroup.Conjugation

/-! The determinant of a parameter action on the connected
neutral group is one. Connectedness gives positivity and
compactness bounds the character and its inverse. -/
@[expose] public section
namespace QINilpotent.PaperII.DoubleWall
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open NormedSpace
open Edge
open Rotations
open WallLine

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}
    {J I S : Set (T →ₗ[ℝ] ℝ)} {H : T}
    {P Q : Submodule ℝ (V →L[ℝ] V)}

theorem cont_det {X U : Type*} [TopologicalSpace X] [NormedAddCommGroup U]
    [NormedSpace ℝ U] [FiniteDimensional ℝ U] (g : X → Module.End ℝ U)
    (h : ∀ u, Continuous fun x => g x u) : Continuous fun x => LinearMap.det (g x) := by
  let f : X → (U →L[ℝ] U) := fun x => LinearMap.toContinuousLinearMap (g x)
  have t : Continuous f := continuous_clm_apply.mpr h
  exact ContinuousLinearMap.continuous_det.comp t

variable (c : ClosedGroup G) (β : T →ₗ[ℝ] ℝ)

theorem action_det_continuous : Continuous (fun A : connected G T =>
    LinearMap.det (action c A.property β)) := by
  refine cont_det (U := rootSpace G T (-β)) (fun A : connected G T => action c A.property β) ?_
  intro X
  apply continuous_induced_rng.mpr
  exact (rot_cont X.val).comp continuous_subtypeVal

theorem action_det_one :
    LinearMap.det (action c (show (1 : V →L[ℝ] V) ∈ connected G T from principal_one _) β) = 1 := by
  have e : action c (show (1 : V →L[ℝ] V) ∈ connected G T from principal_one _) β =
      LinearMap.id := LinearMap.ext fun X => Subtype.ext (rot_one X.val)
  rw [e,LinearMap.det_id]

theorem action_det_pos (a : A ∈ connected G T) : 0 < LinearMap.det (action c a β) := by
  let F (A : connected G T) := LinearMap.det (action c A.property β)
  have : PreconnectedSpace (connected G T) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_connectedComponentIn
  by_contra! h
  obtain ⟨B,_,e⟩ := isPreconnected_univ.intermediate_value
    (Set.mem_univ (⟨A,a⟩ : connected G T)) (Set.mem_univ (⟨1,principal_one _⟩ : connected G T))
    (action_det_continuous c β).continuousOn
    (show (0:ℝ) ∈ Set.Icc (F ⟨A,a⟩) (F ⟨1,principal_one _⟩) from
      ⟨h,le_of_lt (lt_of_lt_of_eq zero_lt_one (action_det_one c β).symm)⟩)
  have t := congrArg LinearMap.det (action_inverse c B.property β)
  change LinearMap.det (action c B.property β) = 0 at e
  rw [map_mul,map_one,e,zero_mul] at t
  exact zero_ne_one t

theorem action_det_le (a : A ∈ connected G T) : LinearMap.det (action c a β) ≤ 1 := by
  let F (A : connected G T) := LinearMap.det (action c A.property β)
  have : CompactSpace (connected G T) := isCompact_iff_compactSpace.mp (connected_compact c T)
  obtain ⟨B,_,m⟩ := isCompact_univ.exists_isMaxOn
    ⟨(⟨1,principal_one _⟩ : connected G T),Set.mem_univ _⟩ (action_det_continuous c β).continuousOn
  have t : F ⟨A * B.val,principal_mul a B.property⟩ ≤ F B := m (Set.mem_univ _)
  have w : F ⟨A * B.val,principal_mul a B.property⟩ =
      LinearMap.det (action c a β) * F B := by
    exact (congrArg LinearMap.det (action_mul c a B.property β)).trans (map_mul _ _ _)
  rw [w] at t
  exact le_of_mul_le_mul_right (t.trans_eq (one_mul _).symm) (action_det_pos c β B.property)

theorem action_det (a : A ∈ connected G T) : LinearMap.det (action c a β) = 1 := by
  have e := congrArg LinearMap.det (action_inverse c a β)
  rw [map_mul,map_one] at e
  exact le_antisymm (action_det_le c β a)
    (e.symm.trans_le (mul_le_of_le_one_right (action_det_pos c β a).le
      (action_det_le c β (connected_adj a))))

end QINilpotent.PaperII.DoubleWall
