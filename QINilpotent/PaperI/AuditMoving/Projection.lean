module

public import QINilpotent.PaperI.AuditMoving.Graded

/-! Paper I §18. In scaled logarithmic coordinates the free projection tends to an onto linear map. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

open PaperII Scaling Geometry Metric Measure
open scoped NNReal ContDiff

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {c : ℕ} {C : CentralFiltration e c} (P : Split C)

variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart H M} {m : ℕ} {D : CentralFiltration d m} (Q : Split D)


variable {P Q} (Φ : Identification P Q)
attribute [local instance] gradedMetric graded_left

variable {n : ℕ} (W : Free.Model (letters Q) n) (hc : c ≤ n)

noncomputable def projectAt (r : ℝ) : W.L →L[ℝ] L :=
  (P.dil r⁻¹).toContinuousLinearMap.comp
    ((W.linear C hc (letter Φ)).comp (W.D.linear W.e r))

noncomputable def projectZero : W.L →L[ℝ] L :=
  W.linear P.central hc (letter Φ)

theorem projectAt_eq {r : ℝ} (pos : 0 < r) (y : W.L) :
    e.exp (P.dil r (projectAt Φ W hc r y)) =
      sourceMap Φ W hc (W.D.δ r (W.e.exp y)) := by
  change e.exp (P.dil r (P.dil r⁻¹ (W.linear C hc (letter Φ) (W.D.linear W.e r y)))) = _
  rw [P.cancel pos.ne',W.exp_linear,W.D.linear_exp _ pos]

theorem projectZero_onto : Function.Surjective (projectZero Φ W hc) := by
  let A := W.hom P.central hc (letter Φ)
  have covers (w : List (P.Layer 0)) :
      ∃ x : W.G, A x = wordPoint (graded P).stratified w := by
    induction w with
    | nil => exact ⟨1,map_one A⟩
    | cons v w ih =>
      obtain ⟨x,hx⟩ := ih
      refine ⟨x * W.H.horizontal.lift (reading Φ v.val),?_⟩
      rw [map_mul,hx,wordPoint]
      apply congrArg
      unfold A
      rw [W.hom_lift,letter_reading,P.fix_layer]
      rfl
  intro y
  obtain ⟨w,hw⟩ := words_onto (graded P).stratified (P.chart.exp y)
  obtain ⟨x,hx⟩ := covers w
  refine ⟨W.e.exp.symm x,P.chart.exp.injective ?_⟩
  unfold projectZero
  rw [W.exp_linear,W.e.exp.apply_symm_apply]
  exact hx.trans hw

variable {R : ℕ → ℝ} (hr : Tendsto R atTop atTop)
include hr

theorem project_tends (x : W.G) :
    Tendsto (fun j => logAt P (R j) (sourceMap Φ W hc (W.D.δ (R j) x))) atTop
      (𝓝 ((W.hom P.central hc (letter Φ) x).log)) := by
  obtain ⟨w,rfl⟩ := words_onto W.H x
  induction w with
  | nil =>
    simp only [wordPoint,map_one]
    exact logAt_fixed P hr 1
  | cons v w ih =>
    have t : Tendsto (fun j => logAt P (R j)
        (sourceMap Φ W hc (W.D.δ (R j) (W.H.horizontal.lift v)))) atTop
        (𝓝 (letter Φ v)) := by
      have e₀ : P.pr 0 (letter Φ v) = letter Φ v := by
        rw [← letter_reading Φ,reading_letter]
      have h := logAt_line P hr (letter Φ v)
      rw [e₀] at h
      refine h.congr' ?_
      filter_upwards [hr.eventually (eventually_gt_atTop 0)] with j hj
      rw [show W.D.δ (R j) (W.H.horizontal.lift v) = W.H.horizontal.lift (R j • v)
        from W.H.scale hj v,sourceMap,W.hom_lift,map_smul (letter Φ)]
    simp only [wordPoint,map_mul,W.hom_lift]
    exact logAt_mul_limit P hr ih t

theorem projectAt_tends (y : W.L) :
    Tendsto (fun j => projectAt Φ W hc (R j) y) atTop (𝓝 (projectZero Φ W hc y)) := by
  have t := project_tends Φ W hc hr (W.e.exp y)
  rw [← W.exp_linear] at t
  refine t.congr' ?_
  filter_upwards [hr.eventually (eventually_gt_atTop 0)] with j hj
  rw [← projectAt_eq Φ W hc hj,logAt,e.exp.symm_apply_apply,P.inv_cancel hj.ne']

end QINilpotent.PaperI.Moving
