module

public import QINilpotent.PaperII.DoubleWall.Volume
public import QINilpotent.PaperII.DoubleWall.Frame

/-! Paper II §12. In long dimension three a single oriented
triple acts quaternionically on the whole short space. The
identity on the complement uses the transported product. -/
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
variable {C W : V →L[ℝ] V}

variable (t : Triple G α X A B C) (d : Pair G D α)
include t d

theorem Triple.volume_on_line (h : multiplicity G (α+α) = 3)
    (z : Z ∈ rootSpace G T (-(α+α))) :
    cliff A (cliff B (cliff C (cliff Z X))) = -cliff Z X := by
  have e := congrArg (fun U => cliff U X) (t.resolve h z)
  simp only [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply] at e
  rw [t.long_volume d z,← e]
  module

theorem Triple.minus_id (h : multiplicity G (α+α) = 3) (v : Y ∈ rootSpace G T (-α)) :
    cliff A (cliff B (cliff C Y)) = -Y := by
  let R := Y - (dot α X Y • X + cliff (cross X Y) X)
  have z := d.long_mem t.u.1 v
  have a : R ∈ rootSpace G T (-α) := Submodule.sub_mem _ v (Submodule.add_mem _
    (Submodule.smul_mem _ _ t.u.1) (d.short_mem z t.u.1))
  have e := t.outside d (d.short_mem t.c.1 a)
    (d.line_right t.u a (t.remainder d v) t.c)
  rw [d.square t.c.1 a,t.c.2,neg_one_smul] at e
  unfold R at e
  simp only [map_sub,map_add,map_smul,t.volume d,t.volume_on_line d h z] at e
  linear_combination (norm := module) e

theorem Triple.hamilton (h : multiplicity G (α+α) = 3) (v : Y ∈ rootSpace G T (-α)) :
    cliff A (cliff B Y) = cliff C Y := by
  have e := t.minus_id d h (d.short_mem t.c.1 v)
  rw [d.square t.c.1 v,t.c.2,neg_one_smul,map_neg,map_neg,neg_inj] at e
  exact e

end QINilpotent.PaperII.DoubleWall
