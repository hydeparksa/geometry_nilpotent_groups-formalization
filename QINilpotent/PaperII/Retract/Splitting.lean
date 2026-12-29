module

public import QINilpotent.PaperII.Retract.Contraction

/-! The graded projection on an exposed horizontal subalgebra
is the limit of lifted automorphisms. -/
@[expose] public section
namespace QINilpotent.PaperII.Retract
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots Orbit Representation Forms Homology Euler Stratified
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {n j : ℕ}
    {E F : Submodule ℝ V} {P Q X : V →L[ℝ] V} {B : L →L[ℝ] L}
    {T : Submodule ℝ (V →L[ℝ] V)} {Y Z : T} {S R : Set (T →ₗ[ℝ] ℝ)} {r s : ℝ}

theorem shifted (H : Stratified e D i c) (h : X ∈ alg (fullGroup H.horizontal)) (r u : ℝ) :
    flow (X + r • 1) u ∈ operators (fullGroup H.horizontal) := by
  rw [flow_shift,← one_mul (flow X u),← smul_mul_assoc]
  exact operators_mul (scalar_blocks H _ (Real.exp_pos _)) ((closed_full H).line h u)

theorem projection_limit (f : Exposes Y r S) (t : Commuting (fullGroup H.horizontal) T) :
    (faceSpace S).starProjection ∈ closure (operators (fullGroup H.horizontal)) :=
  mem_closure_of_tendsto (f.contract t)
    (.of_forall fun u => shifted H (t.le Y.property) (-r) u)

theorem exposed_split (f : Exposes Y r S) (t : Torus (fullGroup H.horizontal) T) :
    Split H (faceSpace S) :=
  split_of_projection H _ (projection_limit f t.toCommuting) (Submodule.starProjection_apply_mem _)
    (fun _ hx => Submodule.starProjection_eq_self_iff.mpr hx)

theorem extend_dilation (H : Stratified e D i c) {u : ℝ} (hu : 0 < u) :
    extend H (u • 1) = D.linear e u := by
  obtain ⟨a,ma,m⟩ := scalar_blocks H u hu
  have l := dilation H hu
  rw [← m] at l ⊢
  exact extend_eq (l.realise H)

theorem extend_scalar (H : Stratified e D i c) (h : P ∈ operators (fullGroup H.horizontal))
    {u : ℝ} (hu : 0 < u) : extend H (u • P) = D.linear e u * extend H P := by
  rw [← one_mul P,← smul_mul_assoc,extend_mul H (scalar_blocks H u hu) h,
    extend_dilation H hu,one_mul]

theorem extend_flow (H : Stratified e D i c) (h : X ∈ alg (fullGroup H.horizontal)) (u : ℝ) :
    Lift e i (flow X u) (extend H (flow X u)).toLinearMap :=
  extend_lift H (subset_closure ((closed_full H).line h u))

theorem flow_on_leaf (H : Stratified e D i c) (h : X ∈ alg (fullGroup H.horizontal))
    (p : ∀ x ∈ E, X x = r • x) (u : ℝ) {y : L} (hy : y ∈ leafSpace e i E) :
    extend H (flow X u) y = D.linear e (Real.exp (u*r)) y :=
  agree (extend_flow H h u) (dilation H (Real.exp_pos (u*r)))
    (fun _ m => flow_eigen (p _ m) u) hy

end QINilpotent.PaperII.Retract
