module

public import QINilpotent.PaperII.ShortSigned.Support

/-! A non-zero admissible part reaches every target. A label with zero derivative on this part has a value occurring in every fibre. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Weak Admissible Fibres Stratified
variable {G L V : Type*}
    [Group G] [MetricSpace G] [IsTopologicalGroup G] [IsIsometricSMul G G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}
    [LocallyCompactSpace G] {B : G ≃ G}
    {J K : ℝ≥0} {A : G →* G} {F : G → G} {C : ℝ}
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [SecondCountableTopology G] [FiniteDimensional ℝ V]
    {s W U : Set G} {a : ℝ}

theorem Contributes.dense (n : Contributes μ e D F s)
    (w : Law H μ F s) (g : ProperGrowth F) : Dense (F '' s) := by
  obtain ⟨a,h⟩ := constant_density w g
  obtain ⟨φ,m⟩ := n
  rw [h] at m
  have ha := left_ne_zero_of_mul m
  intro y
  by_contra miss
  obtain ⟨ψ,q,p,o⟩ := test_bump (e := e) (isClosed_closure.isOpen_compl.mem_nhds miss)
    (subset_univ _)
  have ix : 0 < ∫ y, ψ.val y ∂μ :=
    (test_cont ψ).integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (test_compact ψ) p (o.trans_ne one_ne_zero)
  apply mul_ne_zero ha ix.ne'
  rw [← h ψ]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro x hx
  have z : ψ.val (F x) = 0 := by
    by_contra nz
    exact q (subset_tsupport _ nz) (subset_closure (mem_image_of_mem F hx))
  rw [z,zero_mul]

theorem Contributes.fibre (n : Contributes μ e D F s) (w : Law H μ F s) (g : ProperGrowth F)
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {b : G → Y} (c : LocallyLipschitz b)
    (z : ∀ᵐ x ∂μ, x ∈ s → diff e i b x = 0) :
    ∃ b₀, ∀ y, ∃ x, F x = y ∧ b x = b₀ := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  have f : IsProperMap F :=
    isProperMap_iff_isCompact_preimage.mpr ⟨w.lip.continuous,fun _ => g.compact D w.lip.continuous⟩
  obtain ⟨φ,a⟩ := n
  have k := f.isCompact_preimage (test_compact φ).isCompact
  obtain ⟨u,_,support⟩ := signed_support k
    (fun x hx => subset_tsupport _ (left_ne_zero_of_mul hx)) a c.continuous
  refine ⟨b u,fun y => ?_⟩
  let C := b '' (F ⁻¹' {y})
  have cc : IsClosed C :=
    ((f.isCompact_preimage isCompact_singleton).image c.continuous).isClosed
  suffices b u ∈ C by
    obtain ⟨x,hx,eq⟩ := this
    exact ⟨x,hx,eq⟩
  by_contra miss
  obtain ⟨r,p,q⟩ := nhds_basis_closedBall.mem_iff.mp (cc.isOpen_compl.mem_nhds miss)
  obtain ⟨t,m,sub,q'⟩ := support _ isOpen_ball (mem_ball_self p)
  rw [restrict_restrict (m.preimage c.continuous.measurable),inter_comm] at q'
  have nz : Contributes μ e D F (s ∩ b ⁻¹' t) := ⟨φ,q'⟩
  have d := nz.dense (w.select c z m) g
  have cl := f.isClosedMap _ (isClosed_closedBall (x := b u) (ε := r) |>.preimage c.continuous)
  have inC := closure_minimal
    (image_mono (inter_subset_right.trans <| preimage_mono (sub.trans ball_subset_closedBall))) cl (d y)
  obtain ⟨x,hx,fx⟩ := inC
  exact q hx ⟨x,fx,rfl⟩

end QINilpotent.PaperII.Short
