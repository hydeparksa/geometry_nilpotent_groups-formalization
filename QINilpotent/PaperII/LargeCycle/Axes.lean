module

public import QINilpotent.PaperII.LargeFixed.Target
public import QINilpotent.PaperII.ShortCoupling.Large

/-! The highest line, its paired lowest line and the two auxiliary directions. -/
@[expose] public section
namespace QINilpotent.PaperII.LargeMatrix
open Module Set
open Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne
open scoped Submodule
open SymbolLoss
open Images
open Spherical
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B X Z J J' : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {Y : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {u v w z : V} {k n : ℕ}
    {γ δ ξ η : T →ₗ[ℝ] ℝ} {I : Set (T →ₗ[ℝ] ℝ)}
    {E F : Submodule ℝ V} {H : T} {t s a b : ℝ}
variable (d : Large M Y μ α x J t)

noncomputable def axis : S M := (0,⟨(coroot α).val,d.derived_coroot⟩,0)

noncomputable def line (M : Subgroup (V ≃ₗ[ℝ] V)) : S M := (1,0,0)

noncomputable def cycle : W M J (t*(μ (coroot α)-4)) := ⁅image d x,image d (J x)⁆

theorem on_line (v : V) : (image d v).val (line M) = insertV M v := by
  rw [image_apply]
  apply coords <;> simp [line,insertV_apply,lower_val]

theorem on_axis (v : V) : (image d v).val (axis d) = insertV M ((coroot α).val v) := by
  rw [image_apply]
  apply coords <;> simp [axis,insertV_apply,lower_val]

theorem top_axis : (image d x).val (axis d) = μ (coroot α) • insertV M x := by
  rw [on_axis,d.top_weight,map_smul]

theorem bottom_axis :
    (image d (J x)).val (axis d) = -(μ (coroot α) • insertV M (J x)) := by
  have b := d.rev.twist _ d.derived_coroot x
  rw [d.torus.sym (coroot α).property,d.top_weight,map_smul] at b
  rw [on_axis,← map_smul,b,map_neg,neg_neg]

theorem on_top : (image d x).val (insertV M x) = 0 := by
  obtain ⟨b,h⟩ := d.vanish d.top_weight d.top_weight (by linarith [d.weight])
  rw [image_apply]
  apply coords <;> simp [insertV_apply,lower_val,b,h]

end QINilpotent.PaperII.LargeMatrix
