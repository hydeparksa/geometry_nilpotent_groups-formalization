module

public import QINilpotent.PaperII.Admissible.Law
public import QINilpotent.PaperII.Polynomial.Multiplier
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Restrict an identity against smooth tests to compact subsets
of the target. No global injectivity or properness is required. -/
@[expose] public section
namespace QINilpotent.PaperII.Fibres
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {F : G → G} {x : G} {s U W K : Set G} {n : ℕ}
variable {A : Type*} [MeasurableSpace A] {μ : Measure A} {r : A → ℝ} {f : A → G}

theorem plateau (e : ExpChart G L) (o : IsOpen W) (cp : IsCompact K) (k : K ⊆ W) :
    ∃ φ : Test e W, ∀ x ∈ K, φ.val x = 1 := by
  let S := e.exp ⁻¹' K
  have t : IsCompact S := e.exp.isCompact_preimage.mpr cp
  obtain ⟨R,b⟩ := t.isBounded.subset_ball 0
  have m := (o.preimage e.exp.continuous).inter (isOpen_ball (x := (0 : L)) (ε := R))
  obtain ⟨U,h,a,l⟩ := t.exists_isOpen_closure_subset
    (m.mem_nhdsSet.mpr (subset_inter (preimage_mono k) b))
  obtain ⟨p,hp,_,sp,one⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) h t.isClosed a
  have c : HasCompactSupport p := by
    rw [HasCompactSupport,tsupport,sp]
    exact (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
      (l.trans (inter_subset_right.trans ball_subset_closedBall))
  have sub : tsupport p ⊆ e.exp ⁻¹' W := by
    rw [tsupport,sp]
    exact l.trans inter_subset_left
  refine ⟨ofChart p hp c sub,fun x hx => ?_⟩
  have d : e.exp.symm x ∈ S := by simpa [S]
  exact (one _).mp d

def Vanishes (e : ExpChart G L) (μ : Measure A) (f : A → G) (r : A → ℝ) (W : Set G) : Prop :=
  ∀ φ : Test e W, (∫ x, φ.val (f x) * r x ∂μ) = 0

variable [MeasurableSpace G] [BorelSpace G]

theorem Vanishes.compact (h : Vanishes e μ f r W) (m : Measurable f)
    (t : ∀ φ : Test e W, Integrable (fun x => φ.val (f x) * r x) μ)
    (o : IsOpen W) (cp : IsCompact K) (k : K ⊆ W) :
    (∫ x in f ⁻¹' K, r x ∂μ) = 0 := by
  let : MeasurableSpace L := borel L
  have : BorelSpace L := ⟨rfl⟩
  obtain ⟨φ,hφ⟩ := plateau e o cp k
  have a : Annihilates μ (e.exp.symm ∘ f) (fun x => φ.val (f x) * r x) := by
    intro p hp
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_)) (h (timesTest hp φ))
    have z := timesTest_value hp φ (e.exp.symm (f x))
    simp only [value,e.exp.apply_symm_apply] at z
    rw [z,mul_assoc]
    rfl
  have b := a.set (e.exp.symm.measurable.comp m) (t φ) (cp.measurableSet.preimage e.exp.measurable)
  have eq : (e.exp.symm ∘ f) ⁻¹' (e.exp ⁻¹' K) = f ⁻¹' K := by ext x; simp
  rw [eq] at b
  refine Eq.trans (integral_congr_ae ?_) b
  filter_upwards [ae_restrict_mem (cp.measurableSet.preimage m)] with x hx
  rw [hφ _ hx,one_mul]

end QINilpotent.PaperII.Fibres
