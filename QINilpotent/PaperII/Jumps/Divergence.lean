module

public import QINilpotent.PaperII.Jumps.Typical

/-! Local constancy of the signed density implies the cofactor
divergence identity. Together with the zeroth moment this gives
the density characterisation of admissibility. -/
@[expose] public section
namespace QINilpotent.PaperII.Jumps
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible Fibres Counts Crossing Swept

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}
    [FiniteDimensional ℝ L] {F : G → G}
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    [FiniteDimensional ℝ V]
    {x : G} {v : V} {s U W : Set G} {a b f g : G → ℝ} {Y : G → V}
    {k l : ℝ≥0} {p : ℕ → G → ℝ}

theorem integral_zero_on_support (H : Stratified e D i c) (l : LocallyLipschitz F)
    (j : ∀ᵐ x ∂μ, signed e D F x ≠ 0) (m : MeasurableSet s)
    (p : Local μ F (s.indicator (signed e D F)))
    (n : v ≠ 0) (a : Weak.smooth e f) (k : HasCompactSupport f) :
    (∫ x in tsupport f, s.indicator (flux H F f v) x ∂μ) = 0 := by
  obtain ⟨τ,c⟩ := coordinate H.horizontal n
  have b := local_smooth H a
  obtain ⟨_,d⟩ := Leaf.compact_lip_at 1 (compact_ball_one D) b k
  obtain ⟨I,ci,di,h,y⟩ := atlas c l j a d (isClosed_tsupport f).measurableSet
  have : Countable I := ci.to_subtype
  let B : I → Set G := Subtype.val
  let q : ∀ i, Sheet H F f v (B i) := fun i => Classical.choice (h _ i.property).2.2
  choose R z using fun i => p (q i).window
  have ds : Pairwise (Function.onFun Disjoint B) := di.on_injective Subtype.val_injective
    (fun i => i.property)
  have cover : ∀ᵐ x ∂μ, x ∈ tsupport f → ∃ i, x ∈ B i := by
    filter_upwards [y] with x hx hx'
    obtain ⟨K,t,r⟩ := hx hx'
    exact ⟨⟨K,t⟩,r⟩
  have t := (signed_local H μ l).indicator m
  rw [Sheet.decomposition q c l a m k.isCompact (fun i => (h _ i.property).1) ds cover z]
  exact (integral_congr_ae (zero_ae q c l b k t p ds cover z)).trans (integral_zero _ _)

theorem divergence (H : Stratified e D i c) (l : LocallyLipschitz F)
    (j : ∀ᵐ x ∂μ, signed e D F x ≠ 0) (m : MeasurableSet s)
    (p : Local μ F (s.indicator (signed e D F))) : Law H μ F s := by
  refine ⟨l,m,fun v φ => ?_⟩
  by_cases n : v = 0
  · have h : H.cofactorField F 0 = 0 := by
      funext x
      have z := adjugate_mul (pansu e D F x) 0
      simp only [map_zero,smul_zero] at z
      simp [cofactorField,z]
    simp [n,h]
  have z := integral_zero_on_support H l j m p n (test_smooth φ) (test_compact φ)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero] at z
  · refine (integral_congr_ae (ae_of_all _ fun x => ?_)).trans z
    by_cases h : x ∈ s <;> simp [h,Crossing.flux]
  intro x hx
  have a := image_eq_zero_of_notMem_tsupport (show x ∉ tsupport (gradient e φ.val)
    from fun u => hx (gradient_support e φ.val u))
  by_cases h : x ∈ s <;> simp [h,Crossing.flux,a]

theorem criterion (H : Stratified e D i c) (l : LocallyLipschitz F)
    (j : ∀ᵐ x ∂μ, signed e D F x ≠ 0) (m : MeasurableSet s) :
    Law H μ F s ↔ Local μ F (s.indicator (signed e D F)) :=
  ⟨Counts.of_law,divergence H l j m⟩

end QINilpotent.PaperII.Jumps
