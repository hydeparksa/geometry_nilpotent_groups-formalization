module

public import QINilpotent.PaperII.WallLine.Component

/-! Maximise the trace pairing in a component of the wall
stabiliser. Only the stationary variation and one root variation are
needed to keep the direction of the wall. -/
@[expose] public section
namespace QINilpotent.PaperII.WallLine
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open NormedSpace
open FaceOrbit Wall Envelope

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}
    {J I S : Set (T →ₗ[ℝ] ℝ)} {H : T}
    {P Q : Submodule ℝ (V →L[ℝ] V)}
variable {d : Data G D μ α}

theorem compact_component (g : ClosedGroup G) (E : Submodule ℝ V) :
    IsCompact (MatrixGroup.principal (Face.stabiliser G E)) := by
  have : CompactSpace (operators (Face.stabiliser G E)) :=
    isCompact_iff_compactSpace.mp (Face.compact_stabiliser g E)
  rw [MatrixGroup.principal,connectedComponentIn_eq_image (MatrixGroup.one_mem _)]
  exact isClosed_connectedComponent.isCompact.image continuous_subtypeVal

omit [FiniteDimensional ℝ V] in
theorem torus_preserves (D : T) (μ α : T →ₗ[ℝ] ℝ) : D.val ∈ preserving (piece μ {α}) := by
  intro x hx
  refine face_induction (motive := fun v => D.val v ∈ piece μ {α}) hx ?_
    (by rw [map_zero]; exact Submodule.zero_mem _) ?_
  · intro ν b v m
    rw [mem_hSpace.mp m]
    exact Submodule.smul_mem _ _ (in_face b m)
  intro x y h k
  rw [map_add]
  exact Submodule.add_mem _ h k

theorem Data.maximum (d : Data G D μ α)
    (a : A ∈ operators (Face.stabiliser G (piece μ {α})))
    (m : ∀ B ∈ MatrixGroup.principal (Face.stabiliser G (piece μ {α})),
      height D.val (B*A) ≤ height D.val A) :
    ∃ t : Normalises G T A, 0 < α (t.onT D) := by
  have o := (member.mp a).1
  have b : (rot A D.val)† = rot A D.val := by rw [rot_adj,d.torus.sym D.property]
  have v (X : V →L[ℝ] V) (x : X ∈ alg G) (s : X† = -X) (p : X ∈ preserving (piece μ {α}))
      (r : ℝ) : frob D.val (turn X (rot A D.val) r) ≤ frob D.val (rot A D.val) := by
    rw [← height_turn s]
    exact m _ ((Envelope.closed d.closed _).line_principal (skew_mem d.closed x s p) r)
  have z : br D.val (rot A D.val) = 0 := by
    have e := d.torus.le D.property
    apply stationary b
    apply v _ (d.closed.bracket e (rot_alg d.closed o e)) (skew_br (d.torus.sym D.property) b)
    have p := torus_preserves D μ α
    have q : rot A D.val ∈ preserving (piece μ {α}) :=
      preserves_mul (preserves_mul (member.mp a).2 p) (member.mp (adj_mem_stab a)).2
    rw [br_eq]
    exact Submodule.sub_mem _ (preserves_mul p q) (preserves_mul q p)
  let t := d.torus.normalises d.closed d.regular o z
  refine ⟨t,?_⟩
  obtain ⟨X,u⟩ := unit_exists d.node.1
  have e := neg_ne_zero.mpr d.ne
  have l := d.torus.second_sign d.closed d.polar u.1 e u.ne D (t.onT D)
    (v _ ((alg G).sub_mem u.1.1 (d.raise u.1).1) (skew_difference X)
      (Submodule.sub_mem _ (down u.1) (d.up u.1)))
  have k := t.regular d.closed d.regular _ ⟨d.node.1.2,e⟩
  rw [LinearMap.neg_apply,LinearMap.neg_apply,neg_mul_neg] at l
  rw [LinearMap.neg_apply,neg_ne_zero] at k
  exact lt_of_le_of_ne (nonneg_of_mul_nonneg_right l d.node.1.1) k.symm

theorem Data.directed (d : Data G D μ α)
    (a : A ∈ operators (Face.stabiliser G (piece μ {α}))) :
    ∃ B ∈ MatrixGroup.principal (Face.stabiliser G (piece μ {α})),
      ∃ t : Normalises G T (B*A), 0 < α (t.onT D) := by
  have c := (height_cont D.val).comp (continuous_id.mul_const A)
  obtain ⟨B,hB,m⟩ := (compact_component d.closed (piece μ {α})).exists_isMaxOn
    ⟨1,principal_one _⟩ c.continuousOn
  refine ⟨B,hB,d.maximum (operators_mul (principal_sub _ hB) a) ?_⟩
  intro C hC
  rw [← mul_assoc]
  exact m (principal_mul hC hB)

end QINilpotent.PaperII.WallLine
