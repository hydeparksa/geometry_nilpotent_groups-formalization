module

public import QINilpotent.PaperII.Sobolev.Generator

/-! Identify a horizontal gradient with its matrix in orthonormal
bases. The real and imaginary parts implement complexification of
a real subspace. The operator is the orthogonal projection onto the
orthogonal complement of that subspace. -/
@[expose] public section
namespace QINilpotent.PaperII
open Module MeasureTheory Measure Weak Filter Topology Set Metric
open scoped RealInnerProductSpace ContDiff

namespace Projected
open FiniteType OrthogonalAction
open scoped InnerProductSpace

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
    (B : Submodule ℝ (EuclideanSpace ℝ (κ × ι)))

def complexMember (X : κ × ι → ℂ) : Prop :=
  WithLp.toLp 2 (fun p => (X p).re) ∈ B ∧ WithLp.toLp 2 (fun p => (X p).im) ∈ B

def noRankOne : Prop :=
  ∀ (u : κ → ℂ) (ξ : ι → ℂ), u ≠ 0 → ξ ≠ 0 →
    ¬complexMember B (fun p => u p.1 * ξ p.2)

noncomputable def projection (p q : κ × ι) : ℝ :=
  (Bᗮ.starProjection (EuclideanSpace.basisFun (κ × ι) ℝ q)) p

theorem projection_apply (X : EuclideanSpace ℝ (κ × ι)) (p : κ × ι) :
    apply (projection B) X.ofLp p = (Bᗮ.starProjection X) p := by
  let b := EuclideanSpace.basisFun (κ × ι) ℝ
  have eq := congrArg (fun Y => EuclideanSpace.projₗ p (Bᗮ.starProjection Y)) (b.sum_repr X)
  simp only [_root_.map_sum,map_smul] at eq
  refine Eq.trans ?_ eq
  apply Finset.sum_congr rfl
  intro q _
  exact mul_comm (projection B p q) (X q)

theorem projection_zero (X : κ × ι → ℝ) :
    apply (projection B) X = 0 ↔ WithLp.toLp 2 X ∈ B := by
  let Y : EuclideanSpace ℝ (κ × ι) := WithLp.toLp 2 X
  have eq : apply (projection B) X = 0 ↔ Bᗮ.starProjection Y = 0 := by
    constructor
    · intro h
      exact PiLp.ext fun p => (projection_apply B Y p).symm.trans (congrFun h p)
    · intro h
      exact funext fun p => (projection_apply B Y p).trans
        (congrArg (fun Z : EuclideanSpace ℝ (κ × ι) => Z p) h)
  rw [eq,Submodule.starProjection_apply_eq_zero_iff,Submodule.orthogonal_orthogonal]

theorem projection_complex (X : κ × ι → ℂ) :
    apply (projection B) X = 0 ↔ complexMember B X := by
  rw [complexMember,← projection_zero,← projection_zero]
  constructor
  · intro h
    exact ⟨funext fun p => by
        simpa only [apply,Complex.re_sum,Complex.smul_re,Pi.zero_apply,Complex.zero_re] using
          congrArg Complex.re (congrFun h p),
      funext fun p => by
        simpa only [apply,Complex.im_sum,Complex.smul_im,Pi.zero_apply,Complex.zero_im] using
          congrArg Complex.im (congrFun h p)⟩
  · rintro ⟨hr,hi⟩
    funext p
    apply Complex.ext
    · simpa only [apply,Complex.re_sum,Complex.smul_re,Pi.zero_apply,Complex.zero_re] using
        congrFun hr p
    · simpa only [apply,Complex.im_sum,Complex.smul_im,Pi.zero_apply,Complex.zero_im] using
        congrFun hi p

theorem rankFree_projection : rankFree (projection B) ↔ noRankOne B := by
  constructor
  · exact fun h u ξ hu hξ hB => hu (h ξ hξ u ((projection_complex B _).mpr hB))
  · exact fun h ξ hξ u h0 => Classical.byContradiction fun hu => h u ξ hu hξ ((projection_complex B _).mp h0)

end Projected
end QINilpotent.PaperII
