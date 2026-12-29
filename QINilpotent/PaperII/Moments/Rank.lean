module

public import QINilpotent.PaperII.Sobolev.Projection

/-! The complex rank hypothesis in basis-free real notation and
its implication for the symbol of the projected gradient. -/
@[expose] public section
namespace QINilpotent.PaperII.Moments
open Module NNReal MeasureTheory Measure Filter Topology Metric Set
open scoped ContDiff
open Projected

variable {V E Z : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup E] [Module ℝ E] [AddCommGroup Z] [Module ℝ Z]
    {X : Z →ₗ[ℝ] V →ₗ[ℝ] E}
    {ι κ : Type*} [Fintype ι] [Fintype κ] (v : Basis ι ℝ V) (w : Basis κ ℝ E)

def NoRankOne (X : Z →ₗ[ℝ] V →ₗ[ℝ] E) : Prop :=
  ∀ (l r : V →ₗ[ℝ] ℝ) (u t : E) (z b : Z),
    (∀ y, X z y = l y • u - r y • t) →
    (∀ y, X b y = r y • u + l y • t) →
    (l = 0 ∧ r = 0) ∨ (u = 0 ∧ t = 0)

noncomputable def entries : (V →ₗ[ℝ] E) →ₗ[ℝ] EuclideanSpace ℝ (κ × ι) where
  toFun A := WithLp.toLp 2 fun p : κ × ι => w.coord p.1 (A (v p.2))
  map_add' A B := by ext p; simp
  map_smul' c A := by ext p; simp

noncomputable def matrices (X : Z →ₗ[ℝ] V →ₗ[ℝ] E) :=
  LinearMap.range ((entries v w).comp X)

omit [Fintype ι] in
theorem NoRankOne.arrays (h : NoRankOne X) : noRankOne (matrices v w X) := by
  rintro a ξ ha hξ ⟨⟨z,hz⟩,⟨b,hb⟩⟩
  let l := v.constr ℝ fun j => (ξ j).re
  let r := v.constr ℝ fun j => (ξ j).im
  let u := w.equivFun.symm fun j => (a j).re
  let t := w.equivFun.symm fun j => (a j).im
  have du (j) : w.coord j u = (a j).re :=
    congrFun (w.equivFun.apply_symm_apply _) j
  have dt (j) : w.coord j t = (a j).im :=
    congrFun (w.equivFun.apply_symm_apply _) j
  have re : X z = l.smulRight u - r.smulRight t := by
    apply v.ext
    intro j
    apply w.ext_elem
    intro k
    rw [← Basis.coord_apply,← Basis.coord_apply]
    have q : w.coord k (X z (v j)) = (a k * ξ j).re :=
      congrArg (fun y : EuclideanSpace ℝ (κ × ι) => y (k,j)) hz
    simp only [q,l,r,LinearMap.sub_apply,LinearMap.smulRight_apply,Basis.constr_basis,
      map_sub,map_smul,du,dt,smul_eq_mul,Complex.mul_re]
    ring
  have im : X b = r.smulRight u + l.smulRight t := by
    apply v.ext
    intro j
    apply w.ext_elem
    intro k
    rw [← Basis.coord_apply,← Basis.coord_apply]
    have q : w.coord k (X b (v j)) = (a k * ξ j).im :=
      congrArg (fun y : EuclideanSpace ℝ (κ × ι) => y (k,j)) hb
    simp only [q,l,r,LinearMap.add_apply,LinearMap.smulRight_apply,Basis.constr_basis,
      map_add,map_smul,du,dt,smul_eq_mul,Complex.mul_im]
    ring
  rcases h l r u t z b (DFunLike.congr_fun re) (DFunLike.congr_fun im) with ⟨p,q⟩|⟨p,q⟩
  · apply hξ
    funext j
    apply Complex.ext
    · simpa only [l,Basis.constr_basis,LinearMap.zero_apply] using! DFunLike.congr_fun p (v j)
    · simpa only [r,Basis.constr_basis,LinearMap.zero_apply] using! DFunLike.congr_fun q (v j)
  · apply ha
    funext j
    apply Complex.ext
    · exact (du j).symm.trans (by rw [p,map_zero];rfl)
    · exact (dt j).symm.trans (by rw [q,map_zero];rfl)

end QINilpotent.PaperII.Moments
