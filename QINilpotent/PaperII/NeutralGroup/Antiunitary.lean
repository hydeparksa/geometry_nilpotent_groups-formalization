module

public import QINilpotent.PaperII.NeutralGroup.Determinant

/-! For one long direction an antiunitary action differs from
reflection in a real form by a unitary action. The latter is
realised by a connected neutral rotation. -/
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

theorem Pair.conjugation (r : multiplicity G (α+α) = 1) :
    ∃ C : Module.End ℝ (rootSpace G T (-α)), d.system.short.Orthogonal C ∧ C * C = 1 ∧
      (∀ z x, C (d.system.J z x) = -d.system.J z (C x)) ∧
      LinearMap.det C = (-1 : ℝ) ^ (multiplicity G α / 2) := by
  obtain ⟨Z,h⟩ := unit_exists d.long
  let z : rootSpace G T (-(α+α)) := ⟨Z,h.1⟩
  have m : d.system.long.dot z z = 1 := h.2
  obtain ⟨C,c,k,e,t⟩ := Rotations.conjugation (parameterCore G d.ne) (d.system.J z)
    (d.system.skew z) (d.system.square m)
  refine ⟨C,c,k,fun w x => ?_,t⟩
  have n : z ≠ 0 := fun f => h.ne (congrArg Subtype.val f)
  obtain ⟨a,rfl⟩ := exists_smul_eq_of_finrank_eq_one (K := ℝ) r n w
  rw [map_smul,LinearMap.smul_apply,LinearMap.smul_apply,map_smul,e,smul_neg]

theorem Pair.anti_det (r : multiplicity G (α+α) = 1) (h : d.system.short.Orthogonal R)
    (j : ∀ z, R * d.system.J z = -(d.system.J z * R)) :
    LinearMap.det R = (-1 : ℝ) ^ (multiplicity G α / 2) := by
  obtain ⟨C,c,k,e,t⟩ := d.conjugation r
  have l (z) : Commute (R * C) (d.system.J z) := by
    show R * C * d.system.J z = d.system.J z * (R * C)
    apply LinearMap.ext
    intro x
    have a := DFunLike.congr_fun (j z) (C x)
    rw [mul_apply_eq_comp,LinearMap.neg_apply,mul_apply_eq_comp] at a
    simp only [mul_apply_eq_comp,e,map_neg,a,neg_neg]
  obtain ⟨A,a,_,f⟩ := d.unitary (.inl r) (h.mul c) l
  have b := action_det d.closed α a
  rw [f] at b
  have q : R = R * C * C := by rw [mul_assoc,k,mul_one]
  rw [q,map_mul,b,one_mul,t]

end QINilpotent.PaperII.DoubleWall
