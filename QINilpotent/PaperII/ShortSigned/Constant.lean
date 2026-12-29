module

public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import QINilpotent.PaperII.ShortBlowdown.Degree
public import QINilpotent.PaperII.Moments.Zeroth

/-! Equations short:degree and short:local. Properness turns the local constant-density statement into a statement on the entire target. -/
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

def Density (μ : Measure G) (e : ExpChart G L) (D : Dilations G) (F : G → G)
    (s : Set G) (a : ℝ) : Prop :=
  ∀ φ : Kernel e, (∫ x in s, φ.val (F x) * signed e D F x ∂μ) = a * ∫ y, φ.val y ∂μ

def Contributes (μ : Measure G) (e : ExpChart G L) (D : Dilations G) (F : G → G)
    (s : Set G) : Prop := ∃ φ : Kernel e, (∫ x in s, φ.val (F x) * signed e D F x ∂μ) ≠ 0

omit [IsIsometricSMul G G] [IsTopologicalGroup G] [SecondCountableTopology G]
    [LocallyCompactSpace G] [IsHaarMeasure μ] [BorelSpace G] [FiniteDimensional ℝ L] in
theorem degree_density (deg : Degree.hasDegree μ e D F a)
    (h : ∀ᵐ x ∂μ, x ∉ s → signed e D F x = 0) (m : MeasurableSet s) :
    Density μ e D F s a := by
  intro φ
  rw [← integral_indicator m,← deg φ]
  apply integral_congr_ae
  filter_upwards [h] with x hx
  by_cases b : x ∈ s
  · rw [indicator_of_mem b]
  rw [indicator_of_notMem b,hx b]
  simp

omit [IsIsometricSMul G G] [IsTopologicalGroup G] [SecondCountableTopology G]
    [LocallyCompactSpace G] in
theorem Density.contributes (h : Density μ e D F s a) (n : a ≠ 0) :
    Contributes μ e D F s := by
  obtain ⟨φ,_⟩ := Mollifier.small e μ (univ_mem (f := 𝓝 (1 : G)))
  exact ⟨φ.test,by rw [h φ.test,φ.mass,mul_one];exact n⟩

omit [IsIsometricSMul G G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] in
theorem window (e : ExpChart G L) (f : IsProperMap F) {S : Set G} (h : IsCompact S) :
    ∃ W, Window F (F ⁻¹' W) W ∧ S ⊆ W := by
  obtain ⟨R,b⟩ := (h.image e.exp.symm.continuous).isBounded.subset_closedBall 0
  let r := max R 0 + 1
  let W := e.exp.symm ⁻¹' ball 0 r
  have pos : 0 < r := by unfold r; positivity
  have o : IsOpen W := isOpen_ball.preimage e.exp.symm.continuous
  have cp : IsCompact (e.exp.symm ⁻¹' closedBall 0 r) :=
    e.exp.symm.isCompact_preimage.mpr (isCompact_closedBall _ _)
  have k := isProperMap_iff_isCompact_preimage.mp f |>.2 cp
  have u := o.preimage f.continuous
  refine ⟨W,⟨u,k.of_isClosed_subset isClosed_closure (closure_minimal
    (preimage_mono (preimage_mono ball_subset_closedBall)) k.isClosed),o,
    e.exp.symm.isConnected_preimage.mpr ((convex_ball _ _).isConnected ⟨0,mem_ball_self pos⟩),
    fun y hy => ?_⟩,fun x hx => ?_⟩
  · rw [u.frontier_eq] at hy
    exact hy.2
  · exact mem_ball.mpr <| (mem_closedBall.mp (b (mem_image_of_mem _ hx))).trans_lt
      ((le_max_left _ _).trans_lt (lt_add_one _))

theorem constant_density (w : Law H μ F s) (g : ProperGrowth F) :
    ∃ a : ℝ, Density μ e D F s a := by
  obtain ⟨ψ,_⟩ := Mollifier.small e μ (univ_mem (f := 𝓝 (1 : G)))
  have f : IsProperMap F :=
    isProperMap_iff_isCompact_preimage.mpr ⟨w.lip.continuous,fun _ => g.compact D w.lip.continuous⟩
  refine ⟨∫ x in s, ψ.test.val (F x) * signed e D F x ∂μ,fun φ => ?_⟩
  obtain ⟨W,r,b⟩ := window e f ((test_compact φ).isCompact.union (test_compact ψ.test).isCompact)
  obtain ⟨a,t⟩ := Moments.zeroth (show Moments.Data H μ F s (F ⁻¹' W) W from ⟨w,r⟩)
  have eq (η : Kernel e) (h : tsupport η.val ⊆ W) :
      (∫ x in s, η.val (F x) * signed e D F x ∂μ) = a * ∫ y, η.val y ∂μ := by
    have d := t ⟨η.val,test_smooth η,test_compact η,h⟩
    simp only [one_mul,integral_mul_const] at d
    rw [inter_comm,← restrict_restrict (r.target.measurableSet.preimage f.continuous.measurable)] at d
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      have z : η.val (F x) = 0 := by
        by_contra n
        exact hx (h (subset_tsupport _ n))
      rw [z,zero_mul])] at d
    exact d.trans (mul_comm _ _)
  rw [eq ψ.test (union_subset_iff.mp b).2,ψ.mass,mul_one]
  exact eq φ (union_subset_iff.mp b).1

end QINilpotent.PaperII.Short
