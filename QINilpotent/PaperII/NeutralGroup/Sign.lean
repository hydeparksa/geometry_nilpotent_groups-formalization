module

public import QINilpotent.PaperII.NeutralGroup.Pointwise

/-! A half-turn realises the negative sign. For two orthogonal
long units the product of their generators squares to minus one
and belongs to the skew normaliser. -/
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

theorem Pair.minus (r : 1 < multiplicity G (α+α)) :
    ∃ B, ∃ b : B ∈ connected G T, action d.closed b α = -1 := by
  obtain ⟨X,x⟩ := unit_exists d.long
  obtain ⟨Y,y,o⟩ := second_unit d.long r X
  let a : rootSpace G T (-(α+α)) := ⟨X,x.1⟩
  let b : rootSpace G T (-(α+α)) := ⟨Y,y.1⟩
  let F := d.system.J a * d.system.J b
  have j : d.system.long.dot a b = 0 := o
  have p : F ∈ d.system.normaliser := ⟨_,d.system.product_action j⟩
  have u : d.system.long.dot a a = 1 := x.2
  have v : d.system.long.dot b b = 1 := y.2
  have k : F * F = -1 := by
    unfold F
    rw [← mul_assoc,d.system.sandwich u,j,mul_zero,zero_smul]
    exact (congrArg (fun E => E * d.system.J b) (sub_zero (d.system.J b))).trans (d.system.square v)
  obtain ⟨B,h⟩ := d.realise (d.system.normaliser.smul_mem (2:ℝ) p)
  have f (W) : br B.val W.val = (2 : ℝ) • (F W).val := h W
  refine ⟨_,connected_flow d.closed B (Real.pi / 2),?_⟩
  apply LinearMap.ext
  intro W
  apply Subtype.ext
  change rot (flow B.val (Real.pi / 2)) W.val = -W.val
  rw [rot_flow (d.closed.skew_iff.mp B.property.2).2]
  apply Strings.half_turn (f W)
  rw [f,← mul_apply_eq_comp,k,LinearMap.neg_apply,one_apply_eq_self,
    Submodule.coe_neg,smul_neg,neg_smul]

theorem Pair.exceptional (r : multiplicity G (α+α) = 7)
    (h : d.system.short.Orthogonal R) (c : ∀ z, Commute R (d.system.J z)) :
    ∃ B, ∃ b : B ∈ connected G T, action d.closed b α = R := by
  rcases d.orthogonal_centraliser R (fun {Z} z => c ⟨Z,z⟩) (by omega)
      (fun X => h X X) with e|e
  · refine ⟨1,principal_one _,?_⟩
    rw [e]
    exact LinearMap.ext fun X => Subtype.ext (rot_one X.val)
  rw [e]
  exact d.minus (by omega)

end QINilpotent.PaperII.DoubleWall
