module

public import QINilpotent.PaperII.Automorphisms.Graph

/-! Restriction of a graded flow to the first stratum. The
restriction and its inverse are continuous in the operator norm
and lift to graded group automorphisms. -/
@[expose] public section
namespace QINilpotent.PaperII.Variation
open Module NNReal MeasureTheory Filter Topology Metric Set Cartan NormedSpace
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    [FiniteDimensional ℝ L]
    {A : L →L[ℝ] L}

variable (h : GradedDerivation e i A)

theorem GradedDerivation.commutes (h : GradedDerivation e i A) (j : ℕ) :
    Commute A (H.layer j).toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  intro x
  change A (H.layer j x) = H.layer j (A x)
  induction x using H.layer_induction with
  | zero => simp
  | add x y a b => rw [map_add,map_add,a,b,map_add,map_add]
  | mem l x hx =>
    by_cases v : l = j
    · subst j
      rw [H.layer_eq hx,H.layer_eq (h.layer l x hx)]
    · rw [H.layer_zero v hx,H.layer_zero v (h.layer l x hx),map_zero]

include H h in
theorem GradedDerivation.flow_layer (t : ℝ) (j : ℕ) (x : L) (hx : x ∈ stratum e i j) :
    flow A t x ∈ stratum e i j := by
  have eq : flow A t (H.layer j x) = H.layer j (flow A t x) :=
    DFunLike.congr_fun (((h.commutes H j).smul_left t).exp_left.eq) x
  rw [H.layer_eq hx] at eq
  exact eq.symm ▸ H.layer_mem j (flow A t x)

noncomputable def restriction (A : L →L[ℝ] L) (t : ℝ) :=
  H.first.comp ((flow A t).toLinearMap.comp i)

omit [FiniteDimensional ℝ L] in
theorem restriction_apply (t : ℝ) (v : V) :
    restriction H A t v = H.first (flow A t (i v)) := rfl

omit [FiniteDimensional ℝ L] in
theorem restriction_zero : restriction H A 0 = LinearMap.id := by
  ext v
  rw [restriction_apply,flow_zero,ContinuousLinearMap.id_apply,H.first_incl,LinearMap.id_apply]

variable [FiniteDimensional ℝ V]

theorem restriction_cont (A : L →L[ℝ] L) :
    Continuous (fun t => (restriction H A t).toContinuousLinearMap) := by
  have eq (t : ℝ) : (restriction H A t).toContinuousLinearMap =
      H.first.toContinuousLinearMap.comp ((flow A t).comp i.toContinuousLinearMap) :=
    ContinuousLinearMap.ext fun _ => rfl
  simp only [eq]
  exact continuous_const.clm_comp ((flow_cont A).clm_comp continuous_const)

include h

omit [FiniteDimensional ℝ V] in
theorem GradedDerivation.flow_horizontal (t : ℝ) (v : V) :
    flow A t (i v) = i (restriction H A t v) := by
  rw [restriction_apply,H.incl_first,H.layer_eq
    (h.flow_layer H t 0 _ (mem_first_stratum e i v))]

omit [FiniteDimensional ℝ V] in
theorem GradedDerivation.inverse_block (t : ℝ) :
    (restriction H A t).comp (restriction H A (-t)) = LinearMap.id := by
  ext v
  apply H.injective
  rw [LinearMap.comp_apply,← h.flow_horizontal H,← h.flow_horizontal H,flow_inverse]
  rfl

noncomputable def GradedDerivation.block (h : GradedDerivation e i A) (t : ℝ) : V ≃ₗ[ℝ] V :=
  LinearEquiv.ofLinearMap (restriction H A t) (restriction H A (-t)) (h.inverse_block H t)
    (by simpa only [neg_neg] using h.inverse_block H (-t))

omit [FiniteDimensional ℝ V] in
theorem GradedDerivation.realises (t : ℝ) :
    Realises H (h.block H t) (flow A t) :=
  realise_of_inverse H (B := flow A (-t)) (fun x => by
    simpa only [neg_neg] using flow_inverse A (-t) x) (flow_inverse A t)
    (h.flow_bracket t) (h.flow_layer H t) (h.flow_horizontal H t)

end QINilpotent.PaperII.Variation
