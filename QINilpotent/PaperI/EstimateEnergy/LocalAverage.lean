module

public import QINilpotent.PaperI.EstimateEnergy.LocalRows

/-!
# A local averaging estimate

For small radii a right average on an inner compact set only sees values
in a fixed neighbourhood of that set. Cut off there and use the global
L² estimate. The outer data are the function, its heat row, and the
second derivatives in the remaining directions.
-/
@[expose] public section
namespace QINilpotent.PaperI.Estimates.Heat.Energy
open Set MeasureTheory Measure PaperII PaperII.Weak Cuts Sobolev Module Metric
open scoped RealInnerProductSpace ContDiff Pointwise

universe u

variable {G L : Type u} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    [IsTopologicalGroup G] [FiniteDimensional ℝ L] (A : GradedScale e)
    (φ : Kernel e) {U W K : Set G}

theorem small_shifts (hU : IsCompact U) (hu : U ⊆ interior W) :
    ∃ r ∈ Ioc (0:ℝ) 1, ∀ t ∈ Ioc (0:ℝ) r, ∀ z ∈ U, ∀ g ∈ tsupport φ.val,
      z * A.hom t g ∈ W := by
  let F (p : ℝ × G × G) := p.2.1 * A.hom p.1 p.2.2
  have hc : Continuous F :=
    continuous_snd.fst.mul (e.exp.continuous.comp
      (A.polynomial.continuous.comp (continuous_fst.prodMk
        (e.exp.symm.continuous.comp continuous_snd.snd))))
  have hz : ({0} : Set ℝ) ×ˢ (U ×ˢ tsupport φ.val) ⊆ F ⁻¹' interior W := by
    rintro ⟨t,z,g⟩ ⟨ht,hz,_⟩
    change z * e.exp (A.act t (e.exp.symm g)) ∈ interior W
    rw [show t = 0 from ht,A.zero,e.zero,mul_one]
    exact hu hz
  obtain ⟨P,Q,hP,_,h₀,hQ,h⟩ := generalized_tube_lemma isCompact_singleton
    (hU.prod (test_compact φ)) (isOpen_interior.preimage hc) hz
  obtain ⟨r,hr,hp⟩ := nhds_basis_closedBall.mem_iff.mp
    (hP.mem_nhds (h₀ (mem_singleton (0:ℝ))))
  refine ⟨min r 1,⟨lt_min hr zero_lt_one,min_le_right _ _⟩,?_⟩
  intro t ht z hz g hg
  have hpt : t ∈ P := by
    apply hp
    rw [mem_closedBall,dist_zero_right,Real.norm_of_nonneg ht.1.le]
    exact ht.2.trans (min_le_left _ _)
  exact interior_subset (h (show (t,z,g) ∈ P ×ˢ Q from ⟨hpt,hQ ⟨hz,hg⟩⟩))

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]
    {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {d : ℕ} (H : Stratified e δ i d)

include H in
theorem restrict_error {f : G → ℝ} (g : Kernel e) (hU : IsCompact U)
    (hu : U ⊆ W) (eq : ∀ z ∈ W, f z = g.val z) {t : ℝ}
    (shifts : ∀ z ∈ U, ∀ y ∈ tsupport φ.val, z * A.hom t y ∈ W) :
    realL2 (μ.restrict U) (fun z => f z - scalarAverage μ A t φ f z) ≤
      realL2 μ (fun z => g.val z - scalarAverage μ A t φ g.val z) := by
  have : LocallyCompactSpace G := e.exp.symm.isClosedEmbedding.locallyCompactSpace
  have : SecondCountableTopology G := e.exp.symm.secondCountableTopology
  let : MeasurableSpace L := borel L
  have : BorelSpace L := ⟨rfl⟩
  have := haar_right e δ μ H.smooth
  let w := test μ g - (scaledAction (regular_strong μ) A t).average μ φ (test μ g)
  have he : (w : G → ℝ) =ᵐ[μ] (fun z => g.val z - scalarAverage μ A t φ g.val z) :=
    (Lp.coeFn_sub _ _).trans ((test_ae μ g).sub (scalar_average_ae μ A t φ g))
  have hi : Integrable (fun z => (g.val z - scalarAverage μ A t φ g.val z)^2) μ := by
    apply (L2.integrable_inner (𝕜 := ℝ) w w).congr
    filter_upwards [he] with z hz
    rw [Real.inner_apply,hz,sq]
  apply Real.sqrt_le_sqrt
  refine le_trans (le_of_eq (setIntegral_congr_fun hU.measurableSet ?_))
    (setIntegral_le_integral hi (ae_of_all _ fun _ => sq_nonneg _))
  intro z hz
  have avg : scalarAverage μ A t φ f z = scalarAverage μ A t φ g.val z := by
    apply integral_congr_ae
    filter_upwards with y
    by_cases hy : y ∈ tsupport φ.val
    · rw [eq _ (shifts z hz y hy)]
    · simp [image_eq_zero_of_notMem_tsupport hy]
  dsimp only
  rw [avg,eq _ (hu hz)]

variable [Fintype ι] (b : Basis ι ℝ V)

include H in
/-- The interior averaging estimate when each auxiliary row is a square.
The outer bound `M` may vary with the function and with the radius. -/
theorem inner_gain (hU : IsCompact U) (hK : IsCompact K) (hu : U ⊆ interior K)
    (I : Finset ι) (Y : L) {a : ℕ} (ha : 0 < a)
    (hx : ∀ r > 0, ∀ j ∈ I, A.act r (i (b j)) = r^a • i (b j))
    (hy : ∀ r > 0, A.act r Y = r^(a*2) • Y)
    (axes : ∀ j, ∃ k : ℕ, 0 < k ∧ ∀ r > 0, A.act r (i (b j)) = r^k • i (b j))
    (mass : (∫ g, φ.val g ∂μ) = 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∃ r ∈ Ioc (0:ℝ) 1, ∀ {f : G → ℝ} {M t : ℝ},
      smooth e f → 0 ≤ M → t ∈ Ioc (0:ℝ) r →
      (∫ z in K, f z ^ 2 ∂μ) ≤ M^2 →
      (∫ z in K, heatRow e Y I (fun j => i (b j)) f z ^ 2 ∂μ) ≤ M^2 →
      (∀ j ∉ I, i (b j) ≠ Y →
        (∫ z in K, field e (i (b j)) (field e (i (b j)) f) z ^ 2 ∂μ) ≤ M^2) →
      realL2 (μ.restrict U) (fun z => f z - scalarAverage μ A t φ f z) ≤ B*M*√t := by
  have : LocallyCompactSpace G := e.exp.symm.isClosedEmbedding.locallyCompactSpace
  obtain ⟨W,hW,hUW,hWK⟩ := exists_compact_between hU isOpen_interior hu
  obtain ⟨J,hJ,hWJ,hJK⟩ := exists_compact_between hW isOpen_interior hWK
  obtain ⟨χ,hχ,hχJ,_,one⟩ := cutoff e hW hJ hWJ
  obtain ⟨C,hC,est⟩ := cutoff_rows Y I (fun j => i (b j)) H μ hχ hJ hK hJK hχJ
  obtain ⟨D,hD,gain⟩ := regular_gain μ H b A I Y ha hx hy φ mass
  obtain ⟨r,hr,shift⟩ := small_shifts A φ hU hUW
  refine ⟨D*C,mul_nonneg hD hC,r,hr,?_⟩
  intro f M t hf hm ht hf' hh hz
  have hg : smooth e (fun x => χ x * f x) := ContDiff.mul hχ hf
  let g : Kernel e := ⟨_,hg,hJ.of_isClosed_subset (isClosed_tsupport _)
    (tsupport_mul_subset_left.trans hχJ),subset_univ _⟩
  have eq (z) (hw : z ∈ W) : f z = g.val z := by
    change f z = χ z * f z
    rw [one z hw,one_mul]
  obtain ⟨fg,eg,ag⟩ := est hf hm hf' hh hz
  rw [mul_assoc D C M]
  apply (restrict_error A φ μ H g hU (hUW.trans interior_subset) eq (shift t ht)).trans
  refine gain g ?_ fg eg ⟨ht.1,ht.2.trans hr.2⟩
  intro j
  by_cases hj : i (b j) = Y
  · exact .inl hj
  obtain ⟨k,hk,h⟩ := axes j
  exact .inr ⟨k,hk,h,ag j hj⟩

end QINilpotent.PaperI.Estimates.Heat.Energy
