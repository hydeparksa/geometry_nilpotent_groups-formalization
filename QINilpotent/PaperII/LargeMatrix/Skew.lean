module

public import QINilpotent.PaperII.LargeMatrix.Transform

/-! The sign of the moment makes every matrix skew for the extended form. -/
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
variable (c : ClosedGroup M) (p : PolarGroup M) (g : Reversal M J)

include c p g in
theorem raw_skew (a : ℝ) (v : V) : raw M J a v ∈ skewAdjointLieSubalgebra (wide M J a) := by
  apply (mem _).mpr
  intro u w
  simp only [wide_apply,raw_apply,lower_val,neg_mul,mul_neg,map_neg,
    g.r_trace c p w.2.1.property,Roots.cyclic u.2.1.val (r M J v w.2.2),
    g.r_trace c p u.2.1.property,map_add,map_smul,LinearMap.add_apply,
    LinearMap.smul_apply,smul_eq_mul]
  rw [g.pair_symm u.2.2 v,g.pair_symm u.2.2 (w.2.1.val v),pair_apply J (w.2.1.val v),
    pair_apply J (u.2.1.val v)]
  ring

noncomputable def turn (a : ℝ) : V →ₗ[ℝ] W M J a :=
  (raw M J a).codRestrict _ (raw_skew c p g a)

theorem turn_apply (a : ℝ) (v : V) (w : S M) :
    (turn c p g a v).val w = (a * pair J v w.2.2,lower M J v w.2.2,w.1 • v + w.2.1.val v) := rfl

end QINilpotent.PaperII.LargeMatrix
