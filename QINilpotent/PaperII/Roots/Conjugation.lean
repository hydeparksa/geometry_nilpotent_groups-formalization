module

public import QINilpotent.PaperII.Roots.Triangular

/-! Orthogonal conjugation on the algebra of operators. The same formula
is defined on all matrices, so continuity at a compact element is immediate. -/
@[expose] public section
namespace QINilpotent.PaperII.Roots
open Module Filter Topology Set Metric Variation Adapted MatrixGroup
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}

noncomputable def rot (A : V →L[ℝ] V) : (V →L[ℝ] V) →ₗ[ℝ] (V →L[ℝ] V) :=
  (LinearMap.mulRight ℝ (A†)).comp (LinearMap.mulLeft ℝ A)

theorem rot_eq (A X : V →L[ℝ] V) : rot A X = A * X * A† := rfl

theorem rot_cont (X : V →L[ℝ] V) : Continuous (fun A => rot A X) :=
  (continuous_id.mul_const X).mul continuous_star

theorem rot_adj (A X : V →L[ℝ] V) : (rot A X)† = rot A (X†) := by
  rw [rot_eq,rot_eq,adj_mul,adj_mul,ContinuousLinearMap.adjoint_adjoint,mul_assoc]

theorem rot_mul (A B X : V →L[ℝ] V) : rot (A*B) X = rot A (rot B X) := by
  simp only [rot_eq,adj_mul,mul_assoc]

theorem rot_one (X : V →L[ℝ] V) : rot 1 X = X := by
  rw [rot_eq,show (1 : V →L[ℝ] V)† = 1 from star_one _,one_mul,mul_one]

theorem rot_cancel (a : A ∈ operators (K G)) (X : V →L[ℝ] V) :
    rot (A†) (rot A X) = X := by rw [← rot_mul,(mem_K.mp a).2,rot_one]

theorem cancel_rot (a : A ∈ operators (K G)) (X : V →L[ℝ] V) :
    rot A (rot (A†) X) = X := by rw [← rot_mul,K_mul_adj a,rot_one]

theorem rot_injective (a : A ∈ operators (K G)) : Function.Injective (rot A) :=
  Function.LeftInverse.injective (rot_cancel a)

theorem rot_alg (hg : ClosedGroup G) (a : A ∈ operators (K G)) (x : X ∈ alg G) :
    rot A X ∈ alg G :=
  hg.conj (mem_K.mp a).1 (mem_K.mp (adj_K a)).1 (K_mul_adj a) x

theorem rot_product (a : A ∈ operators (K G)) (X Y : V →L[ℝ] V) :
    rot A (X*Y) = rot A X * rot A Y := by
  rw [rot_eq,rot_eq,rot_eq,← mul_assoc,← mul_assoc,← mul_assoc,
    mul_assoc (A*X) (A†),(mem_K.mp a).2,mul_one]

theorem rot_br (a : A ∈ operators (K G)) (X Y : V →L[ℝ] V) :
    rot A (br X Y) = br (rot A X) (rot A Y) := by
  rw [br_eq,map_sub,rot_product a,rot_product a,br_eq]

theorem rot_apply (a : A ∈ operators (K G)) (X : V →L[ℝ] V) (x : V) :
    rot A X (A x) = A (X x) := by
  change (rot A X * A) x = _
  rw [rot_eq,mul_assoc,(mem_K.mp a).2,mul_one]
  rfl

theorem rot_cross (a : A ∈ operators (K G)) (X : V →L[ℝ] V) (x : V) :
    A (rot (A†) X x) = X (A x) := by rw [← rot_apply a,cancel_rot a]

theorem rot_isometry (a : A ∈ operators (K G)) (X Y : V →L[ℝ] V) :
    frob (rot A X) (rot A Y) = frob X Y := by
  rw [frob_eq,frob_eq,rot_adj,← rot_product a,rot_eq,cyclic,← mul_assoc,(mem_K.mp a).2,one_mul]

end QINilpotent.PaperII.Roots
