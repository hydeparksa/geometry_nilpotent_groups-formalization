module

public import QINilpotent.PaperII.DoubleWall.Mark

/-! Paper II §12, mult:clifford. Keep the two root spaces
inside the common operator algebra. The commutator with a long
lowering on a transposed short lowering gives the Clifford operators. -/
@[expose] public section
namespace QINilpotent.PaperII.DoubleWall
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open NormedSpace
open Edge

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}
    {J I S : Set (T →ₗ[ℝ] ℝ)} {H : T}
    {P Q : Submodule ℝ (V →L[ℝ] V)}
variable {d : Pair G D α}

noncomputable def cliff : (V →L[ℝ] V) →ₗ[ℝ] (V →L[ℝ] V) →ₗ[ℝ] (V →L[ℝ] V) :=
  LinearMap.mk₂ ℝ (fun Z X => br (X†) Z)
    (fun _ _ _ => map_add _ _ _) (fun _ _ _ => map_smul _ _ _)
    (fun _ _ _ => by rw [map_add,map_add br,LinearMap.add_apply])
    (fun _ _ _ => by rw [adj_smul,map_smul br,LinearMap.smul_apply])

noncomputable def cross : (V →L[ℝ] V) →ₗ[ℝ] (V →L[ℝ] V) →ₗ[ℝ] (V →L[ℝ] V) :=
  (4 : ℝ)⁻¹ • br

theorem cliff_apply (Z X : V →L[ℝ] V) : cliff Z X = br (X†) Z := rfl

omit [FiniteDimensional ℝ V] in
theorem cross_apply (X Y : V →L[ℝ] V) : cross X Y = (4 : ℝ)⁻¹ • br X Y := rfl

omit [FiniteDimensional ℝ V] in
theorem four_cross (X Y : V →L[ℝ] V) : br X Y = (4 : ℝ) • cross X Y := by
  rw [cross_apply,smul_inv_smul₀ (by norm_num : (4 : ℝ) ≠ 0)]

theorem pair_cross (α : T →ₗ[ℝ] ℝ) (X Y Z : V →L[ℝ] V) :
    dot (α+α) (cross X Y) Z = dot α (cliff Z X) Y := by
  rw [dot_apply,dot_apply,double_factor,cross_apply,cliff_apply,map_smul frob,
    LinearMap.smul_apply,smul_eq_mul,frob_br (X†),ContinuousLinearMap.adjoint_adjoint,
    frob_symm Z]
  ring

theorem cliff_skew (α : T →ₗ[ℝ] ℝ) (Z X Y : V →L[ℝ] V) :
    dot α (cliff Z X) Y = -dot α X (cliff Z Y) := by
  rw [dot_symm α X,← pair_cross,← pair_cross,cross_apply,cross_apply,br_skew X Y,
    smul_neg,map_neg (dot _),LinearMap.neg_apply]

variable (d : Pair G D α)
include d

theorem Pair.short_mem (z : Z ∈ rootSpace G T (-(α+α))) (u : X ∈ rootSpace G T (-α)) :
    cliff Z X ∈ rootSpace G T (-α) := Wall.returning d.toChamber u z

theorem Pair.long_mem (u : X ∈ rootSpace G T (-α)) (v : Y ∈ rootSpace G T (-α)) :
    cross X Y ∈ rootSpace G T (-(α+α)) := by
  rw [cross_apply,neg_add]
  exact Submodule.smul_mem _ _ (root_bracket d.closed u v)

theorem Pair.square (z : Z ∈ rootSpace G T (-(α+α))) (u : X ∈ rootSpace G T (-α)) :
    cliff Z (cliff Z X) = -(dot (α+α) Z Z) • X := by
  have t := br_jacobi (Z†) Z X
  rw [d.no_triple z u,map_zero,commutator d.toChamber (ne_of_positive d.long) z,
    map_smul br,LinearMap.smul_apply,u.2,LinearMap.neg_apply,d.half,neg_one_smul,
    smul_neg,eq_comm,neg_add_eq_zero] at t
  rw [cliff_apply,cliff_apply,br_adj,ContinuousLinearMap.adjoint_adjoint,br_skew,neg_smul]
  exact congrArg Neg.neg t.symm

end QINilpotent.PaperII.DoubleWall
