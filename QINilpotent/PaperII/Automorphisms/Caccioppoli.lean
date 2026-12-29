module

public import QINilpotent.PaperII.Automorphisms.Bounds
public import QINilpotent.PaperII.Variation.TestBound

/-! Complete red:caccioppoli from red:538. Restriction to one
coset is needed only for the global conclusion. At this stage the
individual blocks lie in the prescribed subgroup. -/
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
    [FiniteDimensional ℝ V]
    {M : Subgroup (V ≃ₗ[ℝ] V)} {a : V ≃ₗ[ℝ] V} {m : ℝ}
    {ι : Type*} [Fintype ι] (v : Basis ι ℝ V)
    (N : Submodule ℝ (EuclideanSpace ℝ (ι × ι)))
    {P : (L →L[ℝ] L) → ℝ}
    {K J : ℝ≥0} {B : G ≃ G} {x : G}
    [LocallyCompactSpace G] [IsIsometricSMul G G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    [SecondCountableTopology G]

open Energy

theorem normal_from_test {ζ : Weak.Kernel e} (hζ : Cut e 1 2 ζ)
    (hp : HomologyTest e D P) {C : ℝ} (hf : LocallyLipschitz B)
    (h : ∀ᵐ x ∂μ, ‖normalPart v N (gradient H B x)‖^2 ≤ C * P (pansu e D B x)) :
    normalEnergy H μ v N B ≤ C * testIntegral μ D ζ P B := by
  let f := fun x => C * (ζ.val x * P (pansu e D B x))
  have g : LocalField μ f := ((field_continuous μ (Weak.test_cont ζ)).pair
    (H.pansu_field μ hf)).postcomp (P := fun p => C * (p.1 * P p.2))
      (continuous_const.mul (continuous_fst.mul (hp.smooth.continuous.comp continuous_snd)))
  have int : Integrable f μ :=
    (g.integrable.integrableOn_isCompact (Weak.test_compact ζ)).integrable_of_forall_notMem_eq_zero
      (fun x hx => by simp [f,image_eq_zero_of_notMem_tsupport hx])
  have pos : 0 ≤ᵐ[μ] f := by
    filter_upwards [h] with x hx
    change 0 ≤ C * (ζ.val x * P (pansu e D B x))
    rw [mul_left_comm]
    exact mul_nonneg (hζ.range x).1 ((sq_nonneg _).trans hx)
  rw [testIntegral,← integral_const_mul]
  refine le_trans (integral_mono_ae
    (normal_integrable H μ v N hf 1) int.integrableOn ?_) (setIntegral_le_integral int pos)
  filter_upwards [ae_restrict_mem measurableSet_ball,ae_restrict_of_ae h] with x hx a
  simpa only [f,(hζ.one x hx).eq_of_nhds,one_mul] using a

theorem HasTests.projected (ht : HasTests H v N M) (hm : ContainsComponent H M) (K J : ℝ≥0) :
    ProjectedEstimate H μ v N M K J := by
  obtain ⟨P,C,hp,hs,h0,hc,b⟩ := ht.ae_bound H v N μ hm K J
  obtain ⟨ζ,hζ⟩ := cut_exists (e := e) (D := D) (by norm_num : (1 : ℝ) < 2)
  obtain ⟨U,hu,h⟩ := test_bound H μ K ζ hζ hp hs h0
  refine ⟨U,hu,fun ε he => ?_⟩
  obtain ⟨A,ha,a⟩ := h (ε/C) (by positivity)
  refine ⟨C*A,by positivity,fun B f => ?_⟩
  refine (normal_from_test H v N μ hζ hp f.lip.locallyLipschitz (b B f)).trans ?_
  refine (mul_le_mul_of_nonneg_left ((Real.le_norm_self _).trans (a B f.lip)) hc.le).trans_eq ?_
  rw [mul_add,← mul_assoc,← mul_assoc,mul_div_cancel₀ _ hc.ne']

theorem HasTests.caccioppoli (ht : HasTests H v N M) (hm : ContainsComponent H M)
    (hn : Projected.noRankOne N) (K J : ℝ≥0) : Caccioppoli H μ M K J :=
  caccioppoli_of_projected H μ v N hn (ht.projected H v N μ hm K J)

end QINilpotent.PaperII.Variation
