module

public import QINilpotent.PaperII.ShortInternal.Theorem

/-! An infinitesimal automorphism acts on all brackets of horizontal vectors. We use only smooth substitution in bracket words. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Variation MatrixGroup Orbit Retract Adapted Roots
open QINilpotent.PaperII.Span Strings Diagram Parabolic
open Stratified Admissible Flow
open scoped InnerProduct
open Homology Representation ContinuousLinearMap
variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F W : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S J : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
variable {R : Type*} [AddCommGroup R] [Module ℝ R] {d : Loss.System (fullGroup H.horizontal) T R}

def Acts (e : ExpChart G L) (i : V →ₗ[ℝ] L) (X : V →L[ℝ] V) (A : L →L[ℝ] L) :=
  ∀ x y, A (e.ad (i x) (i y)) = e.ad (i (X x)) (i y) + e.ad (i x) (i (X y))

theorem acts_of_alg (m : X ∈ alg (fullGroup H.horizontal)) : ∃ A, Acts e i X A := by
  obtain ⟨W,ng,ip,fd,σ,q,h⟩ := words_exist e i c
  obtain ⟨r,hr⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr (h.surjective H))
  let f (t : ℝ) := q.toContinuousLinearMap.comp ((σ.act (flow X t)).comp r.toContinuousLinearMap)
  have p : DifferentiableAt ℝ f 0 :=
    (differentiableAt_const q.toContinuousLinearMap).clm_comp (((σ.smooth.differentiable (by simp)) _).comp 0
      (flow_deriv_zero X).differentiableAt |>.clm_comp (differentiableAt_const r.toContinuousLinearMap))
  have eq (t : ℝ) : f t = extend H (flow X t) := by
    obtain ⟨a,m,e⟩ := (closed_full H).line m t
    unfold f
    rw [← e]
    apply ContinuousLinearMap.ext
    intro x
    change q (σ.act (operator a) (r x)) = extend H (operator a) x
    rw [← words_natural h (extend_realises H m),← LinearMap.comp_apply,hr,LinearMap.id_apply]
  refine ⟨deriv f 0,fun x y => ?_⟩
  have v (z : V) : HasDerivAt (fun t => i (flow X t z)) (i (X z)) 0 := by
    have d := i.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (flow_vector X 0 z)
    rw [flow_zero] at d
    exact d
  have u := (e.ad.hasFDerivAt.comp_hasDerivAt 0 (v x)).clm_apply (v y)
  have w := (ContinuousLinearMap.apply ℝ L (e.ad (i x) (i y))).hasFDerivAt.comp_hasDerivAt 0
    p.hasDerivAt
  simp only [Function.comp_apply,flow_zero,ContinuousLinearMap.id_apply] at u
  refine w.unique (u.congr_of_eventuallyEq (.of_forall fun t => ?_))
  change f t (e.ad (i x) (i y)) = e.ad (i (flow X t x)) (i (flow X t y))
  rw [eq]
  have z := extend_flow H m t
  exact (z.generator x _).trans (by rw [z.first])

theorem Acts.flow_apply {A : L →L[ℝ] L} (a : Acts e i X A) (t : ℝ) (x y : V) :
    flow A t (e.ad (i x) (i y)) = e.ad (i (flow X t x)) (i (flow X t y)) := by
  let f := fun s => flow A (-s) (e.ad (i (flow X s x)) (i (flow X s y)))
  have der (s : ℝ) : HasDerivAt f 0 s := by
    have v (z : V) : HasDerivAt (fun t => i (flow X t z)) (i (X (flow X s z))) s :=
      i.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s (flow_vector X s z)
    have d := (flow_reverse A s).clm_apply ((e.ad.hasFDerivAt.comp_hasDerivAt s (v x)).clm_apply (v y))
    simp only [Function.comp_apply] at d
    rw [_root_.neg_apply,ContinuousLinearMap.comp_apply,← a,neg_add_cancel] at d
    exact d
  have eq := is_const_of_deriv_eq_zero (fun s => (der s).differentiableAt)
    (fun s => (der s).deriv) 0 t
  simp only [f,neg_zero,flow_zero,ContinuousLinearMap.id_apply] at eq
  rw [eq,flow_inverse]

end QINilpotent.PaperII.Short
