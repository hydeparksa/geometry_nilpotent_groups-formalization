module

public import QINilpotent.PaperII.FaceOrbit.Direction

/-! Two faces intersect in the face on the common nodes. The
orthogonal projection from one onto the other lands in this intersection. -/
@[expose] public section
namespace QINilpotent.PaperII.FaceOrbit
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open NormedSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}
    {J I S : Set (T →ₗ[ℝ] ℝ)} {H : T}
    {P Q : Submodule ℝ (V →L[ℝ] V)}

theorem supported (c : Chamber G D) (i : I ⊆ nodes G D) (j : J ⊆ nodes G D)
    (u : ξ ∈ AddSubmonoid.closure I) (v : ξ ∈ AddSubmonoid.closure J) :
    ξ ∈ AddSubmonoid.closure (I ∩ J) := by
  obtain ⟨H,d⟩ := outside c j
  have t := loss_vanish d.vanish v
  clear v
  induction u using AddSubmonoid.closure_induction with
  | mem α a =>
    exact AddSubmonoid.subset_closure ⟨a,of_not_not fun n => zero_ne_one (t.symm.trans (d.unit _ (i a) n))⟩
  | zero => exact zero_mem _
  | add α β a b p q =>
    have w := (d.exact (AddSubmonoid.closure_mono i a)).1
    have z := (d.exact (AddSubmonoid.closure_mono i b)).1
    rw [LinearMap.add_apply] at t
    exact add_mem (p (by linarith)) (q (by linarith))

theorem project_mem (g : Generated G D μ) (i : I ⊆ nodes G D) (j : J ⊆ nodes G D)
    (m : x ∈ piece μ I) : (piece μ J).starProjection x ∈ piece μ (I ∩ J) := by
  refine face_induction (motive := fun v => (piece μ J).starProjection v ∈ piece μ (I ∩ J))
    m ?_ (by rw [map_zero]; exact Submodule.zero_mem _) ?_
  · intro ν a v n
    unfold piece
    by_cases b : ν ∈ Parabolic.weights μ J
    · rw [Submodule.starProjection_eq_self_iff.mpr (in_face b n)]
      exact in_piece (supported g.toChamber i j a.2 b.2) n
    rw [(Submodule.starProjection_apply_eq_zero_iff _).mpr (off_face g.torus.toCommuting b n)]
    exact Submodule.zero_mem _
  intro v w a b
  rw [map_add]
  exact Submodule.add_mem _ a b

theorem intersection (g : Generated G D μ) (i : I ⊆ nodes G D) (j : J ⊆ nodes G D) :
    piece μ I ⊓ piece μ J = piece μ (I ∩ J) := by
  refine le_antisymm ?_ (le_inf (piece_mono inter_subset_left) (piece_mono inter_subset_right))
  intro x m
  have h := project_mem g i j m.1
  rwa [Submodule.starProjection_eq_self_iff.mpr m.2] at h

end QINilpotent.PaperII.FaceOrbit
