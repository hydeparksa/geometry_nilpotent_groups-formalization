module

public import QINilpotent.PaperI.GradedNorm.Compare

/-! In a single bounded step the ordinary and graded products have the same tangent as the scale tends to zero. -/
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

omit [FiniteDimensional ℝ M] in
theorem dil_tangent (a : M) :
    HasDerivAt (fun t : ℝ => Q.dil t a) (Q.pr 0 a) 0 := by
  let c (i : ℕ) := if i = 0 then Q.pr i a else 0
  have ha (i : ℕ) : HasDerivAt (fun t : ℝ => t^(i+1) • Q.pr i a) (c i) 0 := by
    have h := ((hasDerivAt_id' (0:ℝ)).pow (i+1)).smul_const (Q.pr i a)
    cases i with
    | zero => simpa [c] using h
    | succ i => simpa [c] using h
  have eq : ∑ i ∈ Finset.range m, c i = Q.pr 0 a := by
    rw [Finset.sum_eq_single 0]
    · simp [c]
    · exact fun i _ hi => ite_eq_right hi
    · intro h
      rw [Finset.mem_range,not_lt] at h
      simp only [c,ite_true,Q.pr_stop h]
  rw [← eq]
  simp only [Split.dil,Split.weights_eq]
  exact HasDerivAt.fun_sum fun i _ => ha i

noncomputable def addStep (x a : M) (t : ℝ) := Q.prod t x (Q.dil t a)
noncomputable def addGraded (x a : M) (t : ℝ) := Q.prod 0 x (Q.dil t a)

theorem same_tangent (x a b : M) (eq : Q.pr 0 a = Q.pr 0 b) :
    ∃ v, HasDerivAt (addStep Q x a) v 0 ∧ HasDerivAt (addGraded Q x b) v 0 := by
  let f (z : ℝ × M) := Q.prod z.1 x z.2
  have sf : PolynomialMap f :=
    Q.poly_prod (.linear (LinearMap.fst ℝ ℝ M)) (.const x) (.linear (LinearMap.snd ℝ ℝ M))
  let A := fderiv ℝ f (0,0)
  have df : HasFDerivAt f A (0,0) := (sf.smooth.differentiable (by simp) _).hasFDerivAt
  have zero : A (1,0) = 0 := by
    have h := df.comp_hasDerivAt 0 ((hasDerivAt_id' (0:ℝ)).prodMk
      (hasDerivAt_const _ (0:M)))
    exact h.unique (by simpa [Function.comp_def,f] using hasDerivAt_const (0:ℝ) x)
  refine ⟨A (0,Q.pr 0 b),?_,?_⟩
  · have h : HasFDerivAt f A ((0:ℝ),Q.dil 0 a) := by simpa using df
    have ht := h.comp_hasDerivAt 0 ((hasDerivAt_id' _).prodMk (dil_tangent Q a))
    rw [eq,show ((1:ℝ),Q.pr 0 b) = (1,(0:M))+(0,Q.pr 0 b) by simp,
      map_add,zero,zero_add] at ht
    exact ht
  · have h : HasFDerivAt f A ((0:ℝ),Q.dil 0 b) := by simpa using df
    exact h.comp_hasDerivAt 0 ((hasDerivAt_const _ (0:ℝ)).prodMk (dil_tangent Q b))

end QINilpotent.PaperI.Moving
