module

public import QINilpotent.PaperII.Area.Typical

/-! The signed area formula on a relatively compact measurable
source set, with a bounded Borel weight on that set. -/
@[expose] public section
namespace QINilpotent.PaperII.Area
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible Fibres Counts Crossing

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
    {K A : Set G} {r : G → ℝ} {M : ℝ}

theorem formula (H : Stratified e D i c) (l : LocallyLipschitz F)
    (j : ∀ᵐ x ∂μ, signed e D F x ≠ 0) (m : MeasurableSet A) (k : IsCompact (closure A))
    (v : Measurable b) (h : ∀ x ∈ A, ‖b x‖ ≤ M) :
    Integrable (total F A (fun x => b x * sign (signed e D F x))) μ ∧
    (∫ x in A, b x * signed e D F x ∂μ) =
      ∫ y, total F A (fun x => b x * sign (signed e D F x)) y ∂μ := by
  obtain ⟨I,ci,di,p,y⟩ := patches H l j m
  have : Countable I := ci.to_subtype
  let B : I → Set G := Subtype.val
  let q : ∀ i, Patch μ F (signed e D F) (B i) := fun i =>
    Classical.choice (p _ i.property).2.2
  have ds : Pairwise (Function.onFun Disjoint B) :=
    di.on_injective Subtype.val_injective (fun i => i.property)
  have sub (i : I) : B i ⊆ A := (p _ i.property).1
  have cover : ∀ᵐ x ∂μ, x ∈ A → ∃ i, x ∈ B i := by
    filter_upwards [y] with x hx hx'
    obtain ⟨K,t,r⟩ := hx hx'
    exact ⟨⟨K,t⟩,r⟩
  have t := ((signed_local H μ l).integrableOn_isCompact k).mono_set subset_closure
  obtain ⟨i,e⟩ := sum q l.continuous m v h t sub ds cover
  have eq := (Area.avoid D l k cover).mono fun _ d => (on_fibre q sub ds d b).symm
  exact ⟨i.congr eq,e.trans (integral_congr_ae eq)⟩

theorem count_integrable (H : Stratified e D i c) (l : LocallyLipschitz F)
    (j : ∀ᵐ x ∂μ, signed e D F x ≠ 0) (m : MeasurableSet A) (k : IsCompact (closure A)) :
    Integrable (count F (signed e D F) A) μ := by
  simpa only [one_mul] using! (formula H l j m k (measurable_const (a := (1:ℝ)))
    (M := 1) (by simp)).1

theorem density (H : Stratified e D i c) (l : LocallyLipschitz F)
    (j : ∀ᵐ x ∂μ, signed e D F x ≠ 0) (m : MeasurableSet A) (k : IsCompact (closure A))
    (v : Measurable b) (h : ∀ x ∈ A, ‖b (F x)‖ ≤ M) :
    (∫ x in A, b (F x) * signed e D F x ∂μ) =
      ∫ y, b y * count F (signed e D F) A y ∂μ := by
  refine (formula H l j m k (v.comp l.continuous.measurable) h).2.trans ?_
  apply integral_congr_ae
  filter_upwards with y
  rw [count,total,total,← _root_.tsum_mul_left]
  refine tsum_congr fun x => ?_
  rw [Function.comp_apply,show F x.val = y from x.property.2]
  rfl

end QINilpotent.PaperII.Area
