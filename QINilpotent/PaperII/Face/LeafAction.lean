module

public import QINilpotent.PaperII.Face.Stabiliser

/-! The action of the compact stabiliser on the Lie algebra of
the leaf. Continuity comes from the polynomial extension of the block. -/
@[expose] public section
namespace QINilpotent.PaperII.Face
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots Orbit Representation Forms Homology Euler Stratified Retract Detection Coercivity
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {n j : ℕ}
    {E F : Submodule ℝ V} {P Q X : V →L[ℝ] V} {B : L →L[ℝ] L}
    {T : Submodule ℝ (V →L[ℝ] V)} {Y Z : T} {S R : Set (T →ₗ[ℝ] ℝ)} {r s : ℝ}
    {M : Subgroup (V ≃ₗ[ℝ] V)} {α β μ ν : T →ₗ[ℝ] ℝ}

variable [TopologicalSpace (stabiliser M E)]

theorem leaf_action (H : Stratified e D i c) (m : M ≤ fullGroup H.horizontal)
    (cM : Continuous (matrix (G:=M) (E:=E))) :
    ∃ U : LinearAction (stabiliser M E) (leafSpace e i E),
      Graded (H.leafChart E) (H.leaf_invariant E).restrict U ∧
      ∀ k, Restricts (extend H (matrix k)) (U.act k) := by
  let C := stabiliser M E
  let S := leafSpace e i E
  have ma (k : C) : k.val ∈ fullGroup H.horizontal := m k.property.1.1
  have mb (k : C) : matrix k ∈ operators (fullGroup H.horizontal) := ⟨_,ma k,rfl⟩
  have lift (k : C) := extend_lift H (subset_closure (mb k))
  let a := fun k : C => extend H (matrix k)
  let r : C → S →L[ℝ] S := fun k => (a k |>.comp S.subtypeL).codRestrict S
    (fun x => preserves_leaf H (lift k) k.property.2 x.property)
  have he (k : C) : Restricts (extend H (matrix k)) (r k) := fun _ => rfl
  have cont : Continuous r := by
    obtain ⟨p,hp⟩ := S.subtype.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr S.subtype_injective)
    have eq : r = fun k => p.toContinuousLinearMap.comp ((a k).comp S.subtypeL) := by
      funext k
      exact ContinuousLinearMap.ext fun x => (LinearMap.congr_fun hp (r k x)).symm
    rw [eq]
    exact continuous_const.clm_comp (((extend_cont H).comp cM).clm_comp continuous_const)
  let U : LinearAction C S := {
    act := {
      toFun := r
      map_one' := by
        apply ContinuousLinearMap.ext
        intro x
        apply Subtype.ext
        change extend H 1 x.val = x.val
        rw [extend_one]
        rfl
      map_mul' := by
        intro k l
        apply ContinuousLinearMap.ext
        intro x
        apply Subtype.ext
        exact DFunLike.congr_fun (extend_mul H (mb k) (mb l)) x.val }
    cont := cont }
  exact ⟨U,⟨fun k => ((he k).graded_map (lift k) H).lie,
    fun k => ((he k).graded_map (lift k) H).scale⟩,he⟩

end QINilpotent.PaperII.Face
