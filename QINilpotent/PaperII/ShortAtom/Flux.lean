module

public import QINilpotent.PaperII.ShortAtom.Generic
public import QINilpotent.PaperII.Separation.Linearity

/-! One may test the cofactor law in a dense spanning family. Only regularity on the selected set is used to linearise the cofactor. -/
@[expose] public section
namespace QINilpotent.PaperII.ShortDirectional
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Weak Complex Stratified Admissible Fibres Area Short
variable {G L V : Type*}
    [Group G] [MetricSpace G] [IsTopologicalGroup G] [IsIsometricSMul G G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}
    [LocallyCompactSpace G] {B : G ≃ G}
    {J K : ℝ≥0} {F : G → G} {C : ℝ}
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [SecondCountableTopology G] [FiniteDimensional ℝ V]
    {s : Set G}
    (h : AreaMap H μ F s) {b : G → ℝ}

noncomputable def flux {A : Set G} (m : MeasurableSet A) (d : A ⊆ s)
    (φ : Kernel e) : V →ₗ[ℝ] ℝ where
  toFun y := ∫ x in A, gradient e φ.val x (i (H.cofactorField F y x)) ∂μ
  map_add' y z := by
    rw [← integral_add (Separation.test_int H μ h.lip A φ y)
      (Separation.test_int H μ h.lip A φ z)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae h.regular,ae_restrict_mem m] with x q p
    simp only [H.cofactor_regular h.lip (q (d p)),map_add,smul_add]
  map_smul' t y := by
    rw [RingHom.id_apply,← integral_smul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae h.regular,ae_restrict_mem m] with x q p
    simp only [H.cofactor_regular h.lip (q (d p)),map_smul,smul_comm (signed e D F x) t]

theorem flux_eq {A : Set G} (m : MeasurableSet A) (d : A ⊆ s) (φ : Kernel e) (y : V) :
    flux h m d φ y =
      ∫ x, gradient e φ.val x (i (A.indicator (H.cofactorField F y) x)) ∂μ := by
  rw [flux,LinearMap.coe_mk,AddHom.coe_mk,← integral_indicator m]
  apply integral_congr_ae
  filter_upwards with x
  by_cases u : x ∈ A <;> simp [u]

theorem flux_zero {A U : Set G} (m : MeasurableSet A) (d : A ⊆ s)
    (t : A =ᵐ[μ] U) {y : V}
    (b : Forms.divFree μ e i (U.indicator (H.cofactorField F y))) (φ : Kernel e) :
    flux h m d φ y = 0 := by
  rw [flux_eq]
  refine Eq.trans (integral_congr_ae ?_) (b φ)
  filter_upwards [t] with x q
  by_cases r : x ∈ A
  · rw [indicator_of_mem r,indicator_of_mem (q.mp r)]
  rw [indicator_of_notMem r,indicator_of_notMem (mt q.mpr r)]

variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    [MeasurableSpace S] [BorelSpace S] (ν : Measure S) [IsAddHaarMeasure ν]
    {v : S → V}

omit [NormedSpace ℝ S] [FiniteDimensional ℝ S] [BorelSpace S] in
theorem flux_law {A : Set G} (m : MeasurableSet A) (d : A ⊆ s)
    (u : Continuous v) (q : Submodule.span ℝ (range v) = ⊤)
    (w : ∀ᵐ t ∂ν, ∀ φ : Kernel e, flux h m d φ (v t) = 0) : Law H μ F A := by
  refine ⟨h.lip,m,fun y φ => ?_⟩
  rw [← flux_eq h m d]
  have r : flux h m d φ ∘ v = fun _ => 0 :=
    Continuous.ext_on (dense_of_ae w) ((flux h m d φ).continuous_of_finiteDimensional.comp u)
      continuous_const (fun _ a => a φ)
  have f : Submodule.span ℝ (range v) ≤ (flux h m d φ).ker := Submodule.span_le.mpr <| by
    rintro _ ⟨t,rfl⟩
    exact congrFun r t
  rw [q] at f
  exact f Submodule.mem_top

end QINilpotent.PaperII.ShortDirectional
