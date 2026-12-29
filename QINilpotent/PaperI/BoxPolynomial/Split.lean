module

public import QINilpotent.PaperI.BoxPolynomial.Layers

/-! Separate the constant and horizontal linear terms of a polynomial on each dilation orbit. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII PaperII.Weak PaperII.FiniteType Filter Topology MeasureTheory Measure

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)

open Polynomial in
theorem radial_polynomial {p : L → ℂ} {n : ℕ} (h : Poly n p) :
    ∃ a : V →ₗ[ℝ] ℝ, ∀ x : L, ∃ q : Polynomial ℝ, ∀ {t : ℝ}, 0 < t →
      (p (D.linear e t x)).re = (p 0).re + t * a (H.first x) + t^2 * q.eval t := by
  induction h with
  | zero | const =>
    exact ⟨0,fun _ => ⟨0,fun {_} _ => by simp⟩⟩
  | add _ _ u v =>
    obtain ⟨a,ha⟩ := u
    obtain ⟨b,hb⟩ := v
    refine ⟨a+b,fun x => ?_⟩
    obtain ⟨q,hq⟩ := ha x
    obtain ⟨r,hr⟩ := hb x
    refine ⟨q+r,?_⟩
    intro t ht
    rw [Complex.add_re,Complex.add_re,hq ht,hr ht,LinearMap.add_apply,eval_add]
    ring
  | @mul n l p _ u =>
    obtain ⟨a,ha⟩ := u
    refine ⟨(p 0).re • l.comp i,fun x => ?_⟩
    obtain ⟨q,hq⟩ := radial_linear H l x
    obtain ⟨r,hr⟩ := ha x
    refine ⟨q * C (p 0).re + (C (l (i (H.first x))) + X*q) *
      (C (a (H.first x)) + X*r),?_⟩
    intro t ht
    simp only [Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
      sub_zero,map_zero,LinearMap.smul_apply,LinearMap.comp_apply,smul_eq_mul,
      hq ht,hr ht,eval_add,eval_mul,eval_C,eval_X]
    ring

end QINilpotent.PaperI.Geometry
