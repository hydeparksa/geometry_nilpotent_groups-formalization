module

public import QINilpotent.PaperI.EstimateTests.Fields

/-! For horizontal differentiation it is convenient to count moments by
words instead of ordinary degree. The two filtrations are cofinal by
Paper II §2, including for the algebraic dual of the test space. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped ContDiff

open FiniteType

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ} [IsTopologicalGroup G]
    {φ : Kernel e} {m n j : ℕ}

/-- Orthogonality to polynomial distributions of horizontal order below n. -/
def WordCancel (law : smoothLaw e) (i : V →ₗ[ℝ] L) (n : ℕ) (φ : Kernel e) : Prop :=
  ∀ F : Functional e univ, killed (horizontal law univ i) n F → F φ = 0

theorem WordCancel.trivial (law : smoothLaw e) (i : V →ₗ[ℝ] L) (φ : Kernel e) :
    WordCancel law i 0 φ := by
  intro F hF
  rw [hF.eq_zero,LinearMap.zero_apply]

theorem WordCancel.field {law : smoothLaw e} (h : WordCancel law i n φ) (v : V) :
    WordCancel law i (n+1) (testField law univ (i v) φ) := by
  intro F hF
  exact neg_eq_zero.mp (h _ (hF.step v))

theorem WordCancel.neg {law : smoothLaw e} (h : WordCancel law i n φ) :
    WordCancel law i n (-φ) := by
  intro F hF
  rw [map_neg,h F hF,neg_zero]

variable [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L]
    {ν : Measure L} [IsAddHaarMeasure ν] (H : Stratified e δ i c)

omit [IsTopologicalGroup G] [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L] in
theorem connected_chart (e : ExpChart G L) : IsConnected (univ : Set G) := by
  simpa only [image_univ,e.exp.surjective.range_eq] using
    isConnected_univ.image e.exp e.exp.continuous.continuousOn

theorem Cancels.words (h : Cancels ν n φ) : WordCancel (stratifiedLaw H) i n φ := by
  intro F hF
  obtain ⟨p,hp,r⟩ := polynomial_horizontal H ν isOpen_univ (connected_chart e) hF
  exact (r.2 φ).trans (h p hp)

theorem WordCancel.ordinary (h : WordCancel (stratifiedLaw H) i n φ)
    (le : c*(m-1)+1 ≤ n) : Cancels ν m φ := by
  intro p hp
  obtain ⟨F,hF,kill⟩ := (hp.weighted H).killed H ν univ
  exact (hF.2 φ).symm.trans (h _ (kill.mono le))

omit [MeasurableSpace L] [BorelSpace L] in
theorem WordCancel.anyField (h : WordCancel (stratifiedLaw H) i n φ) (v : L) :
    WordCancel (stratifiedLaw H) i (n+1) (testField (stratifiedLaw H) univ v φ) := by
  intro F hF
  apply neg_eq_zero.mp
  rw [← weakField_apply]
  apply h
  induction v using H.layer_induction with
  | mem j v hv => exact (stratum_step H hF hv).mono (by omega)
  | zero => rw [map_zero,LinearMap.zero_apply]; exact killed.zero _ _
  | add v w a b => rw [map_add,LinearMap.add_apply]; exact a.add b

theorem Cancels.field (v : V) (h : Cancels ν n φ)
    (le : c*(m-1)+1 ≤ n+1) : Cancels ν m (testField (stratifiedLaw H) univ (i v) φ) :=
  ((h.words H).field v).ordinary H le

include H in
/-- Smooth homogeneous coefficients cost finitely many moments.
The scale relation is written with both degrees to avoid division. -/
theorem Cancels.times {p : L → ℝ} (hp : ContDiff ℝ ∞ p) {a b : ℕ}
    (sc : Scales e δ a b p) (h : Cancels ν n φ)
    (le : c*(m-1)+1+a ≤ n+b) : Cancels ν m (timesTest hp φ) := by
  intro q hq
  obtain ⟨F,hF,kill⟩ := (hq.weighted H).killed H ν univ
  have bound := killed_times H hp sc (ordinary_bound H kill) le
  obtain ⟨r,hr,rep⟩ := polynomial_ordinary ν isOpen_univ (connected_chart e) bound
  exact (hF.2 _).symm.trans ((rep.2 φ).trans (h r hr))

end QINilpotent.PaperI.Estimates
