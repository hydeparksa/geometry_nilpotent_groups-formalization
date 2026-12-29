module

public import QINilpotent.PaperII.LargeWeight.First
public import Mathlib.Algebra.Lie.SkewAdjoint

/-! The orthogonal Lie algebra on the sum of a line, the derived algebra and the horizontal module. -/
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

abbrev Part (M : Subgroup (V ≃ₗ[ℝ] V)) := ↥(derived (alg M))
abbrev S (M : Subgroup (V ≃ₗ[ℝ] V)) := ℝ × Part M × V

noncomputable def wide (M : Subgroup (V ≃ₗ[ℝ] V)) (J : V →L[ℝ] V) (a : ℝ) :
    LinearMap.BilinForm ℝ (S M) where
  toFun p :=
    { toFun := fun q => -p.1*q.1 + a*(tr (p.2.1.val*q.2.1.val) + pair J p.2.2 q.2.2)
      map_add' := by intros; simp [mul_add]; ring
      map_smul' := by intros; simp; ring }
  map_add' := by
    intros
    apply LinearMap.ext
    intro z
    simp [add_mul]
    ring
  map_smul' := by
    intros
    apply LinearMap.ext
    intro z
    simp
    ring

abbrev W (M : Subgroup (V ≃ₗ[ℝ] V)) (J : V →L[ℝ] V) (a : ℝ) :=
  ↥(skewAdjointLieSubalgebra (wide M J a))

theorem wide_apply (p q : S M) :
    wide M J a p q = -p.1*q.1 + a*(tr (p.2.1.val*q.2.1.val) + pair J p.2.2 q.2.2) := rfl

theorem mem (A : End ℝ (S M)) : A ∈ skewAdjointLieSubalgebra (wide M J a) ↔
    ∀ p q, wide M J a (A p) q = -wide M J a p (A q) := by
  change A ∈ (wide M J a).skewAdjointSubmodule ↔ _
  rw [LinearMap.mem_skewAdjointSubmodule]
  change (∀ p q, wide M J a (A p) q = wide M J a p (-(A q))) ↔ _
  simp only [map_neg]

theorem skew (K : W M J a) : ∀ p q, wide M J a (K.val p) q = -wide M J a p (K.val q) :=
  (mem _).mp K.property

theorem lie_apply (K L : W M J a) (p : S M) :
    (⁅K,L⁆ : W M J a).val p = K.val (L.val p) - L.val (K.val p) := rfl

end QINilpotent.PaperII.LargeMatrix
