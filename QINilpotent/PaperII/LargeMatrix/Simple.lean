module

public import QINilpotent.PaperII.LargeMatrix.Diagonal

/-! The highest line commutes with the first lowering in every multiplicity when the mark exceeds five. -/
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

noncomputable def image : V →ₗ[ℝ] W M J (t*(μ (coroot α)-4)) :=
  turn d.closed d.polar d.rev _

theorem image_apply (v : V) (w : S M) :
    (image d v).val w =
      (t*(μ (coroot α)-4) * pair J v w.2.2,lower M J v w.2.2,w.1 • v + w.2.1.val v) := rfl

theorem simple (h : X ∈ rootSpace M T (-α)) :
    ⁅image d x,image d (X x)⁆ = 0 := by
  apply Subtype.ext
  apply LinearMap.ext
  intro u
  rw [lie_apply]
  apply sub_eq_zero.mpr
  rw [image_apply,image_apply,image_apply,image_apply]
  have z := d.first_weight h
  have l : 8 < μ (coroot α) + (μ (coroot α) - 2) := by linarith [d.weight]
  have r : 8 < μ (coroot α) - 2 + μ (coroot α) := by linarith
  obtain ⟨k,m⟩ := d.vanish d.top_weight z (by linarith)
  obtain ⟨j,n⟩ := d.vanish z d.top_weight (by linarith)
  have f := (closed_alg d.closed).ideal.le u.2.1.property
  obtain ⟨a,b⟩ := d.vanish_act d.top_weight z l f
  obtain ⟨c,e⟩ := d.vanish_act z d.top_weight r f
  apply coords
  · simp [k,j,a,c]
  · simp [lower_val,m,n,b,e]
  simp only [lower_val,neg_apply,← sub_eq_add_neg]
  exact d.balance h _

end QINilpotent.PaperII.LargeMatrix
