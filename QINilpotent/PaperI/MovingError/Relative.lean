module

public import QINilpotent.PaperI.MovingError.Quadratic

/-! Right division in the graded group cancels the common tangent. This quantity can be telescoped along a path. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric
open scoped NNReal

variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart H M} {m : ℕ} {D : CentralFiltration d m} (Q : Split D)

noncomputable def relative (z : M × M) := Q.prod 0 z.1 (-z.2)

theorem rel_poly : PolynomialMap (relative Q) :=
  Q.poly_prod (.const 0) (.linear (LinearMap.fst ℝ M M)) (PolynomialMap.linear (LinearMap.snd ℝ M M)).neg

theorem rel_common (x y b : M) (t : ℝ) :
    relative Q (addGraded Q x b t,addGraded Q y b t) = relative Q (x,y) := by
  apply Q.chart.exp.injective
  simp only [relative,addGraded,← Q.chart_mul,Q.chart.neg]
  group

theorem rel_tangent (x y a b : M) (eq : Q.pr 0 a = Q.pr 0 b) :
    HasDerivAt (fun t => relative Q (addStep Q x a t,addGraded Q y b t)) 0 0 := by
  obtain ⟨v,hv,hv'⟩ := same_tangent Q x a b eq
  obtain ⟨w,-,hw⟩ := same_tangent Q y b b rfl
  let A := fderiv ℝ (relative Q) (x,y)
  have dr : HasFDerivAt (relative Q) A (x,y) :=
    ((rel_poly Q).smooth.differentiable (by simp) _).hasFDerivAt
  have r : HasFDerivAt (relative Q) A (addStep Q x a 0,addGraded Q y b 0) := by
    simpa only [addStep,addGraded,Q.dil_zero,Q.prod_right] using dr
  have r' : HasFDerivAt (relative Q) A (addGraded Q x b 0,addGraded Q y b 0) := by
    simpa only [addGraded,Q.dil_zero,Q.prod_right] using dr
  have h := r.comp_hasDerivAt 0 (hv.prodMk hw)
  have h' := r'.comp_hasDerivAt 0 (hv'.prodMk hw)
  have z : A (v,w) = 0 := h'.unique (by
    simp only [Function.comp_def,rel_common]
    exact hasDerivAt_const _ _)
  rw [z] at h
  exact h

theorem increment_bound {K : Set M} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ y ∈ K, ∀ a ∈ K, ∀ b ∈ K,
      Q.pr 0 a = Q.pr 0 b → ∀ t ∈ Icc (0:ℝ) 1,
      dist (relative Q (addStep Q x a t,addGraded Q y b t)) (relative Q (x,y)) ≤ C*t^2 := by
  let f (z : ℝ × M × M × M × M) :=
    relative Q (addStep Q z.2.1 z.2.2.2.1 z.1,addGraded Q z.2.2.1 z.2.2.2.2 z.1)
  have p : PolynomialMap f := by
    have pt : PolynomialMap (fun z : ℝ × M × M × M × M => z.1) :=
      .linear (LinearMap.fst ℝ ℝ (M × M × M × M))
    have ps : PolynomialMap (fun z : ℝ × M × M × M × M => z.2) :=
      .linear (LinearMap.snd ℝ ℝ (M × M × M × M))
    have pu := ps.map (LinearMap.snd ℝ _ _)
    have pv := pu.map (LinearMap.snd ℝ _ _)
    exact (rel_poly Q).comp
      ((Q.poly_prod pt (ps.map (LinearMap.fst ℝ _ _)) (Q.poly_dil pt
          (pv.map (LinearMap.fst ℝ _ _)))).pair
        (Q.poly_prod (.const 0) (pu.map (LinearMap.fst ℝ _ _)) (Q.poly_dil pt
          (pv.map (LinearMap.snd ℝ _ _)))))
  obtain ⟨C,hC,h⟩ := quadratic (p.smooth.of_le (by simp)) (hK.prod (hK.prod (hK.prod hK)))
  refine ⟨C,hC,fun x hx y hy a ha b hb eq t ht => ?_⟩
  have est := h (x,y,a,b) ⟨hx,hy,ha,hb⟩ (rel_tangent Q x y a b eq) t ht
  simpa only [f,addStep,addGraded,Q.dil_zero,Q.prod_right] using est

end QINilpotent.PaperI.Moving
