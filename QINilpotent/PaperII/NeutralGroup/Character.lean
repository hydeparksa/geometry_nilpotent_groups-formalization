module

public import QINilpotent.PaperII.NeutralGroup.Realisation

/-! With one long direction its determinant is the sign
character. The kernel consists of the unitary actions and
the opposite sign acts antiunitarily. -/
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
variable (d : Pair G D α)
    {R : Module.End ℝ (rootSpace G T (-α))}
    {L : Module.End ℝ (rootSpace G T (-(α+α)))}

theorem long_sign {Z : Type*} [AddCommGroup Z] [Module ℝ Z] [FiniteDimensional ℝ Z]
    {f : Rotations.Frame Z} {L : Module.End ℝ Z} (r : finrank ℝ Z = 1) (h : f.Orthogonal L) :
    L = 1 ∨ L = -1 := by
  obtain ⟨t,e,_⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one r L
  let i : Fin (finrank ℝ Z) := ⟨0,by omega⟩
  have g := h (f.e i) (f.e i)
  rw [e,LinearMap.smul_apply,LinearMap.id_apply,map_smul (f.dot),LinearMap.smul_apply,
    map_smul,smul_eq_mul,smul_eq_mul,f.unit,mul_one,← sq] at g
  rcases sq_eq_one_iff.mp g with p|p
  · left
    rw [e,p,one_smul]
    rfl
  · right
    rw [e,p,neg_one_smul]
    rfl

theorem Pair.character (r : multiplicity G (α+α) = 1) (h : Symmetry d.system R L) :
    (L = 1 ∧ (∀ z, Commute R (d.system.J z)) ∧
      ∃ B, ∃ b : B ∈ connected G T, action d.closed b α = R) ∨
    (L = -1 ∧ ∀ z, R * d.system.J z = -(d.system.J z * R)) := by
  rcases long_sign r h.long with k|k
  · subst L
    exact .inl ⟨rfl,fun z => h.intertwine z,d.central_realisation h⟩
  right
  refine ⟨k,fun z => ?_⟩
  rw [h.intertwine,k,LinearMap.neg_apply,one_apply_eq_self,map_neg]
  apply LinearMap.ext
  intro X
  rw [mul_apply_eq_comp,LinearMap.neg_apply,LinearMap.neg_apply,mul_apply_eq_comp]

end QINilpotent.PaperII.DoubleWall
