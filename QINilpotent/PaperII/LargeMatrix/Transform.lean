module

public import QINilpotent.PaperII.LargeMatrix.Form

/-! The off-diagonal matrices supplied by evaluation and the invariant moment. -/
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

theorem coords {p q : S M} (h : p.1 = q.1) (k : p.2.1.val = q.2.1.val)
    (e : p.2.2 = q.2.2) : p = q :=
  Prod.ext h (Prod.ext (Subtype.ext k) e)

noncomputable def lower (M : Subgroup (V ≃ₗ[ℝ] V)) (J : V →L[ℝ] V) (v w : V) : Part M :=
  ⟨-r M J v w,Submodule.neg_mem _ (moment_mem M v (J w))⟩

theorem lower_val (v w : V) : (lower M J v w).val = -r M J v w := rfl

noncomputable def raw (M : Subgroup (V ≃ₗ[ℝ] V)) (J : V →L[ℝ] V) (a : ℝ) :
    V →ₗ[ℝ] End ℝ (S M) :=
  LinearMap.mk₂ ℝ
    (fun v p => (a * pair J v p.2.2,lower M J v p.2.2,p.1 • v + p.2.1.val v))
    (by
      intro u v p
      apply coords
      · simp [mul_add]
      · simp [lower_val,add_comm]
      simp
      abel)
    (by
      intro s u p
      apply coords
      · simp; ring
      · simp [lower_val]
      simp [smul_add,smul_comm s])
    (by
      intro v p q
      apply coords
      · simp [mul_add]
      · simp [lower_val,add_comm]
      simp [add_smul]
      abel)
    (by
      intro s v p
      apply coords
      · simp; ring
      · simp [lower_val]
      simp [smul_add,smul_smul])

theorem raw_apply (v : V) (p : S M) :
    raw M J a v p = (a * pair J v p.2.2,lower M J v p.2.2,p.1 • v + p.2.1.val v) := rfl

end QINilpotent.PaperII.LargeMatrix
