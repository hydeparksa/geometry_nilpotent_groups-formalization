module

public import QINilpotent.PaperII.WallLine.Thin

/-! On the wall the Lie algebra of the compact stabiliser
acts through the skew operator X minus its adjoint. -/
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
variable (d : Thin G D μ α X)
include d

theorem Thin.root_axis (z : Z ∈ rootSpace G T β) :
    compress (piece μ {α}) (piece μ {α}) (Z-Z†) ∈
      ℝ ∙ compress (piece μ {α}) (piece μ {α}) (X-X†) := by
  by_cases b : β = 0
  · subst β
    have a := d.torus.adj_root d.closed d.polar z
    rw [neg_zero] at a
    rw [d.trivial (Submodule.sub_mem _ z a) (skew_difference Z)]
    exact Submodule.zero_mem _
  by_cases m : β = -α
  · subst β
    rw [d.multiple Z z,adj_smul,← smul_sub, map_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  by_cases p : β = α
  · subst β
    have a := d.torus.adj_root d.closed d.polar z
    have e : Z-Z† = -(Z†-(Z†)†) := by rw [ContinuousLinearMap.adjoint_adjoint,neg_sub]
    rw [e,d.multiple _ a,adj_smul,← smul_sub,map_neg,map_smul]
    exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  rw [map_sub _ Z,← compress_adj,d.invisible z b m p,map_zero,sub_zero]
  exact Submodule.zero_mem _

theorem Thin.axis (z : Z ∈ alg (Face.stabiliser G (piece μ {α}))) :
    Z ∈ preserving (piece μ {α}) ∧ ∃ r : ℝ,
      compress (piece μ {α}) (piece μ {α}) Z =
        r • compress (piece μ {α}) (piece μ {α}) (X-X†) := by
  have t s := member.mp ((Envelope.closed d.closed _).line z s)
  have k : Z ∈ alg (K G) := mem_alg fun s => (t s).1
  obtain ⟨a,b⟩ := d.closed.skew_iff.mp k
  refine ⟨deriv_mem (flow_deriv_zero Z) (.of_forall fun s => (t s).2),?_⟩
  let E := piece μ {α}
  let P := ℝ ∙ compress E E (X-X†)
  have h : compress E E (Z-Z†) ∈ P := by
    refine d.torus.root_induction d.closed
      (motive := fun A => compress E E (A-A†) ∈ P) a
      (fun _ _ m => d.root_axis m) (by simp) ?_
    intro A B u v
    rw [map_add,add_sub_add_comm,map_add]
    exact P.add_mem u v
  rw [b,sub_neg_eq_add,← two_smul ℝ,map_smul] at h
  have f : compress E E Z ∈ P := (P.smul_mem_iff (two_ne_zero : (2 : ℝ) ≠ 0)).mp h
  obtain ⟨r,e⟩ := Submodule.mem_span_singleton.mp f
  exact ⟨r,e.symm⟩

end QINilpotent.PaperII.WallLine
