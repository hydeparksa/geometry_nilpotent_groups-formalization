module

public import QINilpotent.PaperII.NeutralGroup.Symmetry

/-! If a linear map reverses every Clifford generator it
interchanges the signs of each triple product. Applied to
a triple based at u this forces two orthogonality relations. -/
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
    (g : ∀ z, R * d.system.J z = -(d.system.J z * R))
include g

theorem Pair.flip_J (a : A ∈ rootSpace G T (-(α+α))) (u : X ∈ rootSpace G T (-α)) :
    (R ⟨cliff A X,d.short_mem a u⟩).val = -cliff A (R ⟨X,u⟩).val := by
  have e := DFunLike.congr_fun (g ⟨A,a⟩) (⟨X,u⟩ : rootSpace G T (-α))
  rw [mul_apply_eq_comp,LinearMap.neg_apply,mul_apply_eq_comp] at e
  exact congrArg Subtype.val e

variable {C : V →L[ℝ] V}

theorem Pair.flip_volume (t : Triple G α X A B C) :
    let Y := (R ⟨X,t.u.1⟩).val
    cliff A (cliff B (cliff C Y)) = Y := by
  have c := d.short_mem t.c.1 t.u.1
  have b := d.short_mem t.b.1 c
  have a := d.short_mem t.a.1 b
  have e : (⟨cliff A (cliff B (cliff C X)),a⟩ : rootSpace G T (-α)) = -⟨X,t.u.1⟩ :=
    Subtype.ext (t.volume d)
  have f := congrArg (fun U => (R U).val) e
  rw [d.flip_J g t.a.1 b,d.flip_J g t.b.1 c,d.flip_J g t.c.1 t.u.1,
    map_neg,map_neg,neg_neg,map_neg,map_neg R,Submodule.coe_neg,neg_inj] at f
  exact f

theorem Pair.flip_perp (t : Triple G α X A B C) :
    let Y := (R ⟨X,t.u.1⟩).val
    dot α Y X = 0 ∧ dot α (cliff A X) Y = 0 := by
  let Y := (R ⟨X,t.u.1⟩).val
  have h : cliff A (cliff B (cliff C Y)) = Y := d.flip_volume g t
  have e (Z : V →L[ℝ] V) (z : Z ∈ rootSpace G T (-α)) :
      dot α Y (cliff A (cliff B (cliff C Z))) = dot α Y Z := by
    conv_lhs => arg 1; rw [← h]
    rw [d.dot_image t.a.1 (d.short_mem t.b.1 (d.short_mem t.c.1 z)),t.a.2,one_mul,
      d.dot_image t.b.1 (d.short_mem t.c.1 z),t.b.2,one_mul,d.dot_image t.c.1 z,t.c.2,one_mul]
  have f := e X t.u.1
  rw [t.volume d,map_neg] at f
  have k := e (cliff A X) (d.short_mem t.a.1 t.u.1)
  rw [Triple.ca_prod d t,d.square t.b.1 t.u.1,t.b.2,neg_one_smul,map_neg,map_neg,
    dot_symm α Y] at k
  exact ⟨by linarith,by linarith⟩

end QINilpotent.PaperII.DoubleWall
