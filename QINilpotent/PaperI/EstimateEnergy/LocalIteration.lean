module

public import QINilpotent.PaperI.EstimateEnergy.LocalAverage
public import QINilpotent.PaperI.EstimateEnergy.Absorb

/-!
# From a local gain to arbitrary decay

Apply the local estimate on a finite chain of nested balls to the same
function. Each step shrinks the cost of the outer norm by a factor
`C / r`. The cost of the residuals may depend on the chosen scale.
-/
@[expose] public section
namespace QINilpotent.PaperI.Estimates.Heat.Energy
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric

universe u

variable {G : Type u} [MetricSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ] {U W T : Set G}

/-- Restriction to a smaller set can only decrease the norm. -/
theorem realL2_mono {f : G → ℝ} (hf : Continuous f) (hT : IsCompact T) (hu : U ⊆ T) :
    realL2 (μ.restrict U) f ≤ realL2 (μ.restrict T) f :=
  Real.sqrt_le_sqrt (setIntegral_mono_set ((hf.pow 2).continuousOn.integrableOn_compact hT)
    (ae_of_all _ fun _ => sq_nonneg _) (Eventually.of_forall hu))

private theorem realL2_split {f g : G → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hU : IsCompact U) :
    realL2 (μ.restrict U) f ≤ realL2 (μ.restrict U) (fun z => f z - g z) +
      realL2 (μ.restrict U) g := by
  have mem {h : G → ℝ} (hc : Continuous h) : MemLp h 2 (μ.restrict U) :=
    (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
      ((hc.pow 2).continuousOn.integrableOn_compact hU)
  have he := (Lp.coeFn_sub ((mem hf).toLp f) ((mem hg).toLp g)).trans
    ((mem hf).coeFn_toLp.sub (mem hg).coeFn_toLp)
  rw [realL2_ae _ (mem hf).coeFn_toLp,realL2_ae _ (mem hg).coeFn_toLp,realL2_ae _ (f := fun z => f z - g z) he]
  exact norm_le_norm_sub_add _ _

/-- Turn pointwise control on a compact set into a bound for the norm. -/
theorem realL2_uniform {f : G → ℝ} (hf : Continuous f) (hT : IsCompact T)
    {D : ℝ} (hd : 0 ≤ D) (h : ∀ z ∈ T, |f z| ≤ D) :
    realL2 (μ.restrict T) f ≤ √(μ.real T) * D := by
  unfold realL2
  rw [← Real.sqrt_sq hd,← Real.sqrt_mul measureReal_nonneg]
  apply Real.sqrt_le_sqrt
  rw [← smul_eq_mul,← setIntegral_const]
  exact setIntegral_mono_on ((hf.pow 2).continuousOn.integrableOn_compact hT)
    (continuousOn_const.integrableOn_compact hT) hT.measurableSet
    (fun z hz => sq_le_sq.mpr ((h z hz).trans (le_abs_self D)))

variable {L : Type u} [Group G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} [IsTopologicalGroup G] [FiniteDimensional ℝ L]
    (A : GradedScale e) (φ : Kernel e)

variable {ν : Measure G} [IsHaarMeasure ν]
    {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {d : ℕ} (H : Stratified e δ i d)
    [Fintype ι] (b : Basis ι ℝ V)

include H in
private theorem inner_step (hU : IsCompact U) (hW : IsCompact W) (hT : IsCompact T)
    (hu : U ⊆ interior W) (hw : W ⊆ T)
    (I : Finset ι) (Y : L) {a : ℕ} (ha : 0 < a)
    (hx : ∀ r > 0, ∀ j ∈ I, A.act r (i (b j)) = r^a • i (b j))
    (hy : ∀ r > 0, A.act r Y = r^(a*2) • Y)
    (axes : ∀ j, ∃ k : ℕ, 0 < k ∧ ∀ r > 0, A.act r (i (b j)) = r^k • i (b j))
    (mass : (∫ g, φ.val g ∂ν) = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ r : ℝ in atTop, ∀ {f : G → ℝ} {M D : ℝ},
      smooth e f → 0 ≤ M → 0 ≤ D →
      realL2 (ν.restrict T) (heatRow e Y I (fun j => i (b j)) f) ≤ M →
      (∀ j ∉ I, i (b j) ≠ Y →
        realL2 (ν.restrict T) (field e (i (b j)) (field e (i (b j)) f)) ≤ M) →
      (∀ z ∈ U, |scalarAverage ν A (r^2)⁻¹ φ f z| ≤ D) →
      realL2 (ν.restrict U) f ≤ C/r * (realL2 (ν.restrict W) f + M) + √(ν.real T)*D := by
  have : LocallyCompactSpace G := e.exp.symm.isClosedEmbedding.locallyCompactSpace
  obtain ⟨C,hC,t,ht,gain⟩ := inner_gain A φ ν H b hU hW hu I Y ha hx hy axes mass
  have small : Tendsto (fun r : ℝ => (r^2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by decide : 2 ≠ 0))
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_gt_atTop 0,small.eventually (gt_mem_nhds ht.1)]
    with r hr hs f M D hf hm hd hh hz h
  have hn : 0 ≤ realL2 (ν.restrict W) f := Real.sqrt_nonneg _
  have g := scalar_continuous ν A (r^2)⁻¹ φ hf.continuous
  have rest {v : G → ℝ} (hv : Continuous v) (hv' : realL2 (ν.restrict T) v ≤ M) :
      (∫ z in W, v z ^ 2 ∂ν) ≤ (realL2 (ν.restrict W) f + M)^2 :=
    (Real.sqrt_le_iff.mp (((realL2_mono ν hv hT hw).trans hv').trans
      (le_add_of_nonneg_left hn))).2
  have step := gain hf (add_nonneg hn hm) (show (r^2)⁻¹ ∈ Ioc 0 t from ⟨by positivity,hs.le⟩)
    (Real.sqrt_le_iff.mp (le_add_of_nonneg_right hm : realL2 (ν.restrict W) f ≤ _)).2
    (rest (heat_cont _ _ _ H.smooth hf) hh) (fun j hj hj' =>
      rest ((hf.field H.smooth _).field H.smooth _).continuous (hz j hj hj'))
  rw [Real.sqrt_inv,Real.sqrt_sq hr.le,mul_right_comm C _ r⁻¹,← div_eq_mul_inv] at step
  apply (realL2_split ν hf.continuous g hU).trans
  refine add_le_add step ((realL2_uniform ν g hU hd h).trans ?_)
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt
    (measureReal_mono (hu.trans (interior_subset.trans hw)) hT.measure_lt_top.ne)) hd

variable (ν)

include H in
/-- Arbitrary interior decay from a small average on the middle ball
and polynomial bounds for the function and residuals on the unit ball.
The scale-dependent constant `K` multiplies only the residual. -/
theorem inner_decay (I : Finset ι) (Y : L) {a : ℕ} (ha : 0 < a)
    (hx : ∀ r > 0, ∀ j ∈ I, A.act r (i (b j)) = r^a • i (b j))
    (hy : ∀ r > 0, A.act r Y = r^(a*2) • Y)
    (axes : ∀ j, ∃ k : ℕ, 0 < k ∧ ∀ r > 0, A.act r (i (b j)) = r^k • i (b j))
    (mass : (∫ g, φ.val g ∂ν) = 1) {ρ σ : ℝ} (_hρ : 0 < ρ) (hρσ : ρ < σ) (hσ : σ < 1)
    (s p : ℕ) {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ r : ℝ in atTop, ∃ K : ℝ, 0 ≤ K ∧ ∀ {f : G → ℝ} {U B : ℝ},
      smooth e f → 0 ≤ U →
      realL2 (ν.restrict (e.exp '' closedBall 0 1)) f ≤ M*r^p*U →
      realL2 (ν.restrict (e.exp '' closedBall 0 1))
        (heatRow e Y I (fun j => i (b j)) f) ≤ M*r^p*|B| →
      (∀ j ∉ I, i (b j) ≠ Y →
        realL2 (ν.restrict (e.exp '' closedBall 0 1))
          (field e (i (b j)) (field e (i (b j)) f)) ≤ M*r^p*|B|) →
      (∀ z ∈ e.exp '' closedBall 0 σ, |scalarAverage ν A (r^2)⁻¹ φ f z| ≤ N/r^s*U) →
      realL2 (ν.restrict (e.exp '' closedBall 0 ρ)) f ≤ C/r^s*U + K*|B| := by
  let R (n : ℕ) := σ - (σ-ρ)*(1/2)^n
  have pos (n : ℕ) : 0 < (σ-ρ)*(1/2)^n :=
    mul_pos (sub_pos.mpr hρσ) (by positivity)
  have inc (n : ℕ) : R n < R (n+1) := by
    unfold R
    rw [pow_succ]
    linarith only [pos n]
  let D (t : ℝ) := e.exp '' closedBall (0 : L) t
  have compact (t : ℝ) : IsCompact (D t) := (isCompact_closedBall _ _).image e.exp.continuous
  have mid (n : ℕ) : D (R n) ⊆ D σ :=
    image_mono (closedBall_subset_closedBall (sub_le_self _ (pos n).le))
  have sub (n : ℕ) : D (R n) ⊆ D 1 :=
    (mid n).trans (image_mono (closedBall_subset_closedBall hσ.le))
  have inside (n : ℕ) : D (R n) ⊆ interior (D (R (n+1))) := by
    unfold D
    rw [← e.exp.image_interior]
    exact image_mono ((closedBall_subset_ball (inc n)).trans
      (interior_maximal ball_subset_closedBall isOpen_ball))
  choose C hC step using fun n => inner_step A φ H b (compact (R n))
    (compact (R (n+1))) (compact 1) (inside n) (sub (n+1)) I Y ha hx hy axes mass
  obtain ⟨F,hF⟩ := ((finite_Iio (s+p)).image C).bddAbove
  have le (n : ℕ) (hn : n < s+p) : C n ≤ |F| :=
    (hF (mem_image_of_mem C hn)).trans (le_abs_self _)
  have small : Tendsto (fun r : ℝ => |F|/r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  let J := √(ν.real (D 1))*N
  have hJ : 0 ≤ J := by unfold J; positivity
  refine ⟨|F|^(s+p)*M + 2*J,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 0,small.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    (eventually_all_finite (finite_Iio (s+p))).mpr (fun n _ => step n)] with r hr hs h
  let L' := |F|/r * (M*r^p)
  have hl : 0 ≤ L' := by unfold L'; positivity
  refine ⟨2*L',by positivity,?_⟩
  intro f U B hf hu outer heat aux avg
  let u := fun n => realL2 (ν.restrict (D (R n))) f
  change realL2 (ν.restrict (D ρ)) f ≤ _
  rw [← show R 0 = ρ by simp [R]]
  refine nested_decay (u := u) (s := s) (a := p) (L := L') (N := J)
    hr (abs_nonneg F) hs.le (by positivity)
    ((realL2_mono ν hf.continuous (compact 1) (sub _)).trans outer) ?_
  intro n hn
  apply (h n hn hf (by positivity : 0 ≤ M*r^p*|B|) (by positivity : 0 ≤ N/r^s*U)
    heat aux (fun z hz => avg z (mid n hz))).trans
  have un : 0 ≤ u (n+1) := Real.sqrt_nonneg _
  apply (add_le_add_left (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (le n hn) hr.le)
    (by positivity : 0 ≤ u (n+1) + M*r^p*|B|)) _).trans
  unfold u J L'
  exact le_of_eq (by ring)

end QINilpotent.PaperI.Estimates.Heat.Energy
