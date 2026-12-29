module

public import QINilpotent.PaperI.TransportMonic.Distinguished
public import QINilpotent.PaperI.TransportMonic.Product

/-! Separation of two sets of slopes. A scalar monic relation excludes every remaining character after the two products force the distinguished frequency to vanish. -/
@[expose] public section
namespace QINilpotent.PaperI.Transport
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Measure Estimates

open FiniteType ComplexPair Ordered

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ} [IsTopologicalGroup G]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {α κ : Type*} {H : Stratified e δ i c} {v : Basis α ℝ V}
    {I Y : α} {x y : Family e μ}
    [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L]
    {ν : Measure L} [IsAddHaarMeasure ν]
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {K : E →ₗ[ℝ] Family e μ} [Finite α]

theorem Edges.separate (h : Edges H v ν K Y) (X : E) {a : ℝ}
    (p : letter H v Y (K X) ∈ torsion (squareCosts μ) H ν (i (v I) - a • i (v Y)))
    (q : ∃ w : List ℝ, a ∉ w ∧ High (Square μ) ν
      (operatorWord μ H (i (v I)) (i (v Y)) w (letter H v Y (K X)))) :
    High (Square μ) ν (letter H v Y (K X)) := by
  let f := letter H v Y (K X)
  let S := {r : Row α Unit | (∃ d, (grading (fun _ => 1) (fun _ => 0)).pure d r) ∧
    evaluate (operators μ H v) (fun _ => ofReal f) r ∈ complexHigh e μ ν (squareCosts μ)}
  have g : Graded (fun _ => 1) (fun _ => 0) S := fun _ h => h.1
  have pos (j : α) : 0 < (fun _ : α => 1 : α → ℕ) j := one_pos
  refine character_real H (squareCosts μ) v pos g ?_ (f := fun _ => f) (fun _ h => h.2) ()
  intro χ hn z hz
  by_contra h0
  have nz : z () ≠ 0 := fun h => h0 (funext fun j => by cases j; exact h)
  have imp (w : List ℝ)
      (hw : High (Square μ) ν (operatorWord μ H (i (v I)) (i (v Y)) w f)) :
      ∃ b ∈ w, χ I = (b:ℂ) * χ Y := by
    have e := hz (offsets I Y w) ⟨⟨_,offsets_pure I Y w⟩,by
      rw [offsets_eval]
      exact (real_high_iff (squareCosts μ)).mpr hw⟩
    by_contra! hne
    exact offsets_symbol I Y w χ z nz hne e
  obtain ⟨k,hk⟩ := p
  obtain ⟨w,hw,qw⟩ := q
  obtain ⟨b,hb,eb⟩ := imp w qw
  obtain ⟨a',ha',ea⟩ := imp (List.replicate k a)
    (by simpa only [operatorWord,List.map_replicate,List.prod_replicate] using hk)
  rw [(List.mem_replicate.mp ha').2] at ea
  have ne : (a:ℂ) ≠ (b:ℂ) := by
    exact Complex.ofReal_injective.ne (show a ≠ b from fun eq => hw (eq ▸ hb))
  have y0 := (mul_eq_zero.mp (show ((a:ℂ) - (b:ℂ)) * χ Y = 0 by
    rw [sub_mul,← ea,← eb,sub_self])).resolve_left (sub_ne_zero.mpr ne)
  obtain ⟨j,hj⟩ : ∃ j, χ j ≠ 0 := Function.ne_iff.mp hn
  obtain ⟨m,r,hr,er⟩ := h.relation X j
  have e := hz r ⟨⟨_,hr.pure⟩,er⟩
  have yy : ∀ l ∈ ({Y} : Set α), χ l = 0 := by
    rintro l (rfl : l = Y)
    exact y0
  rw [hr.symbol pos yy] at e
  exact mul_ne_zero (pow_ne_zero _ hj) nz e

end QINilpotent.PaperI.Transport
