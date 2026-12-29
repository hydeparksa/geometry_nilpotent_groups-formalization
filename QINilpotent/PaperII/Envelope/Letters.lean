module

public import QINilpotent.PaperII.Wall.Conclusion

/-! Operators that preserve the wall, together with their adjoints,
and commute with a specified endomorphism. They are closed under
commutators. -/
@[expose] public section
namespace QINilpotent.PaperII.Envelope
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open NormedSpace
open FaceOrbit Wall

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {E F : Submodule ℝ V} {P R Z : V →L[ℝ] V}
    {L : Type*} [AddCommGroup L] [Module ℝ L]
    {φ : (V →L[ℝ] V) →ₗ[ℝ] L} {n : ℕ} {u v w : List (V →L[ℝ] V)}

structure Letter (G : Subgroup (V ≃ₗ[ℝ] V)) (E : Submodule ℝ V) (P X : V →L[ℝ] V) : Prop where
  mem : X ∈ alg G
  adj : X† ∈ alg G
  row : X ∈ preserving E
  col : X† ∈ preserving E
  comm : Commute X P
  star : Commute (X†) P

theorem Letter.flip (a : Letter G E P X) : Letter G E P (X†) :=
  ⟨a.adj,by rw [ContinuousLinearMap.adjoint_adjoint]; exact a.mem,
    a.col,by rw [ContinuousLinearMap.adjoint_adjoint]; exact a.row,
    a.star,by rw [ContinuousLinearMap.adjoint_adjoint]; exact a.comm⟩

theorem Letter.sub (a : Letter G E P X) (b : Letter G E P Y) :
    Letter G E P (X-Y) := by
  refine ⟨Submodule.sub_mem _ a.mem b.mem,?_,Submodule.sub_mem _ a.row b.row,?_,
    a.comm.sub_left b.comm,?_⟩
  · rw [map_sub]; exact Submodule.sub_mem _ a.adj b.adj
  · rw [map_sub]; exact Submodule.sub_mem _ a.col b.col
  rw [map_sub]
  exact a.star.sub_left b.star

theorem Letter.bracket (a : Letter G E P X) (b : Letter G E P Y) (g : ClosedGroup G) :
    Letter G E P (br X Y) := by
  have m {A B : V →L[ℝ] V} (u : A ∈ preserving E) (v : B ∈ preserving E) :
      br A B ∈ preserving E := Submodule.sub_mem _ (preserves_mul u v) (preserves_mul v u)
  have f {A B : V →L[ℝ] V} (u : Commute A P) (v : Commute B P) : Commute (br A B) P :=
    (u.mul_left v).sub_left (v.mul_left u)
  refine ⟨g.bracket a.mem b.mem,?_,m a.row b.row,?_,f a.comm b.comm,?_⟩
  · rw [br_adj]; exact g.bracket b.adj a.adj
  · rw [br_adj]; exact m b.col a.col
  rw [br_adj]
  exact f b.star a.star

end QINilpotent.PaperII.Envelope
