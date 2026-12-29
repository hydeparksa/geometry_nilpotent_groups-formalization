module

public import QINilpotent.PaperII.LargeCycle.Planes

/-! The positive quadrant of the two coefficients is preserved by bracketing with the commutator. -/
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

def Positive (K : W M J (t*(μ (coroot α)-4))) :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ K.val (line M) = a • insertV M x ∧
    K.val (axis d) = b • insertV M x

theorem start : Positive d (image d x) :=
  ⟨1,μ (coroot α),one_pos,d.mark_positive,by rw [on_line,one_smul],top_axis d⟩

theorem positive_bracket {K} (p : Positive d K) : Positive d ⁅cycle d,K⁆ := by
  obtain ⟨a,b,u,v,h,k⟩ := p
  let q := μ (coroot α)
  let rho := t*(q-4)+t*q
  have n : 0 < q := d.mark_positive
  have r : 0 < q-4 := by unfold q; linarith [d.weight]
  have z := d.positive
  have l : 0 < rho := by unfold rho; positivity
  refine ⟨a*rho+2*t*b,b*rho+2*q*(t*(q-4))*a,by positivity,by positivity,?_,?_⟩
  · rw [lie_apply,h,cycle_line,map_smul,map_smul,cycle_top,k]
    unfold rho q
    module
  rw [lie_apply,k,cycle_axis,map_smul,map_smul,cycle_top,h]
  unfold rho q
  module

theorem positive_ne {K} (p : Positive d K) : K ≠ 0 := by
  intro e
  obtain ⟨a,_,h,_,b,_⟩ := p
  rw [e] at b
  have f : a • x = 0 := congrArg (fun w : S M => w.2.2) b.symm
  exact smul_ne_zero h.ne' d.nonzero f

end QINilpotent.PaperII.LargeMatrix
