module

public import QINilpotent.PaperI.BoxWeak.Theorem

/-! The linear term along an ordinary dilation depends only on the first stratum. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII PaperII.Weak PaperII.FiniteType Filter Topology MeasureTheory Measure

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)

theorem radial_linear (l : L →ₗ[ℝ] ℝ) (x : L) :
    ∃ q : Polynomial ℝ, ∀ {t : ℝ}, 0 < t →
      l (D.linear e t x) = t * l (i (H.first x)) + t^2 * q.eval t := by
  induction x using H.layer_induction with
  | zero => exact ⟨0,fun {_} _ => by simp⟩
  | add x y a b =>
    obtain ⟨p,hp⟩ := a
    obtain ⟨q,hq⟩ := b
    refine ⟨p+q,?_⟩
    intro t ht
    rw [map_add,map_add,hp ht,hq ht,map_add,map_add,map_add,Polynomial.eval_add]
    ring
  | mem j x hx =>
    cases j with
    | zero =>
      refine ⟨0,?_⟩
      intro t ht
      rw [H.weight hx ht,pow_one,map_smul,smul_eq_mul,H.incl_first,H.layer_eq hx]
      simp
    | succ j =>
      refine ⟨Polynomial.X^j * Polynomial.C (l x),?_⟩
      intro t ht
      rw [H.weight hx ht,map_smul,smul_eq_mul,H.incl_first,H.layer_zero (by omega) hx,
        map_zero,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C,
        pow_succ,pow_succ]
      ring

end QINilpotent.PaperI.Geometry
