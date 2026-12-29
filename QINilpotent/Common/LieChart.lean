module

public import QINilpotent.Common.Adjoint
public import QINilpotent.Common.LieTriple

/-! The derivative of conjugation gives the Lie algebra of the
exponential chart. Continuous homomorphisms preserve the bracket. -/
@[expose] public section
namespace QINilpotent.ExpChart
open scoped ContDiff

variable {G H L M : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup M] [NormedSpace ℝ M]
    {e : ExpChart G L} {d : ExpChart H M}

theorem logHom_Ad (f : G →* H) (hf : Continuous f) (g : G) (x : L) :
    e.logHom d f hf (e.Ad g x) = d.Ad (f g) (e.logHom d f hf x) := by
  apply d.exp.injective
  simp only [exp_logHom,exp_Ad,map_mul,map_inv]

variable (law : ContDiff ℝ ∞ e.product)

include law in
theorem logHom_ad (hd : ContDiff ℝ ∞ d.product) (f : G →* H) (hf : Continuous f) (x y : L) :
    e.logHom d f hf (e.ad x y) = d.ad (e.logHom d f hf x) (e.logHom d f hf y) := by
  have der := (e.logHom d f hf).hasFDerivAt.comp_hasDerivAt 0 (ad_deriv_apply law x y)
  have eq (s : ℝ) : f (e.exp (s • x)) = d.exp (s • e.logHom d f hf x) := map_line e d f hf x s
  simp only [Function.comp_def,logHom_Ad,eq] at der
  exact der.unique (ad_deriv_apply hd _ _)

include law in
theorem Ad_ad (g : G) (x y : L) :
    e.Ad g (e.ad x y) = e.ad (e.Ad g x) (e.Ad g y) :=
  logHom_ad law law (MulAut.conj g).toMonoidHom
    ((continuous_const.mul continuous_id).mul continuous_const) _ _

include law in
theorem ad_self (x : L) : e.ad x x = 0 := by
  have der := ad_deriv_apply law x x
  simp only [Ad_line] at der
  exact der.unique (hasDerivAt_const _ _)

include law in
theorem ad_skew (x y : L) : e.ad x y = -e.ad y x := by
  have h := ad_self law (x+y)
  simp only [map_add,add_apply,ad_self law,zero_add,add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

include law in
theorem ad_leibniz (x y z : L) :
    e.ad x (e.ad y z) = e.ad (e.ad x y) z + e.ad y (e.ad x z) := by
  have lhs := ad_deriv_apply law x (e.ad y z)
  simp only [Ad_ad law] at lhs
  have rhs := (e.ad.hasFDerivAt.comp_hasDerivAt 0 (ad_deriv_apply law x y)).clm_apply
    (ad_deriv_apply law x z)
  apply lhs.unique
  simpa only [Function.comp_def,zero_smul,e.zero,Ad_one] using rhs

@[instance_reducible] noncomputable def lieRing (law : ContDiff ℝ ∞ e.product) : LieRing L where
  bracket x y := e.ad x y
  add_lie x y z := by
    change e.ad (x+y) z = _
    rw [map_add,add_apply]
  lie_add x y z := map_add (e.ad x) y z
  lie_self := ad_self law
  leibniz_lie := ad_leibniz law

@[instance_reducible] noncomputable def lieAlgebra (law : ContDiff ℝ ∞ e.product) :
    let _ := lieRing law
    LieAlgebra ℝ L :=
  let _ := lieRing law
  { toModule := NormedSpace.toModule
    lie_smul := fun t x y => map_smul (e.ad x) t y }

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

noncomputable def triple (law : ContDiff ℝ ∞ e.product) (i : V →ₗ[ℝ] L) : Triple V L :=
  let _ := lieRing law
  let _ := lieAlgebra law
  lieTriple i

theorem triple_apply (i : V →ₗ[ℝ] L) (x y z : V) :
    (triple law i).T x y z = e.ad (i x) (e.ad (i y) (i z)) := rfl

end QINilpotent.ExpChart
