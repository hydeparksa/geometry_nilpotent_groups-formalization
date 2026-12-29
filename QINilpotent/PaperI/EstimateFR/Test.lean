module

public import QINilpotent.PaperI.EstimateFR.Joint

/-! Positive-time test functions and the distributional transpose of
the heat operator in exponential coordinates. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped ContDiff SchwartzMap

namespace Heat
open Operator
variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    [FiniteDimensional ℝ L] [IsTopologicalGroup G] {c : ℕ}
    (C : CentralFiltration e c) {ι : Type*} (X : ι → L) {P : Operator ι}

/-- The positive-time test space. The time slices are given as kernels on
the group, while smoothness and support are stated in product coordinates. -/
structure TimeTest (e : ExpChart G L) where
  slice : ℝ → Kernel e
  smooth : ContDiff ℝ ∞ (joint (asSchwartz ∘ slice))
  compact : HasCompactSupport (joint (asSchwartz ∘ slice))
  positive : tsupport (joint (asSchwartz ∘ slice)) ⊆ future L

namespace TimeTest
variable (φ : TimeTest e)

noncomputable def val := joint (asSchwartz ∘ φ.slice)

omit [FiniteDimensional ℝ L] [IsTopologicalGroup G] in
theorem all (g : L × ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (ht : tsupport g ⊆ future L) : ∃ φ : TimeTest e, φ.val = g := by
  have sm (t : ℝ) : ContDiff ℝ ∞ (fun x => g (x,t)) :=
    hg.comp (contDiff_id.prodMk contDiff_const)
  have cp (t : ℝ) : HasCompactSupport (fun x => g (x,t)) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (IsCompact.image (show IsCompact (tsupport g) from hc) continuous_fst) ?_
    intro x h
    exact ⟨(x,t),subset_tsupport _ h,rfl⟩
  let f : ℝ → Kernel e := fun t => ofChart _ (sm t) (cp t) (by simp)
  have eq : joint (asSchwartz ∘ f) = g := by
    funext p
    exact value_ofChart (e := e) (Ω := univ) (sm p.2) (cp p.2) (by simp) p.1
  refine ⟨⟨f,?_,?_,?_⟩,eq⟩
  · rwa [eq]
  · rwa [eq]
  · rwa [eq]

noncomputable def space (P : Operator ι) := spatial C X (adj P) (asSchwartz ∘ φ.slice)

noncomputable def transpose (P : Operator ι) (p : L × ℝ) :=
  φ.space C X P p - time φ.val p

theorem space_apply (P : Operator ι) (p : L × ℝ) :
    φ.space C X P p = value (onK C.smooth X (adj P) (φ.slice p.2)) p.1 := by
  change onS C X _ (asSchwartz _) _ = _
  rw [onS_test,asSchwartz_apply]

theorem space_support : tsupport (φ.space C X P) ⊆ tsupport φ.val :=
  spatial_support C X _

omit [FiniteDimensional ℝ L] [IsTopologicalGroup G] in
theorem time_support : tsupport (time φ.val) ⊆ tsupport φ.val :=
  tsupport_fderiv_apply_subset ℝ _

theorem transpose_support : tsupport (φ.transpose C X P) ⊆ tsupport φ.val :=
  (tsupport_sub _ _).trans (union_subset (φ.space_support C X) φ.time_support)

theorem space_continuous : Continuous (φ.space C X P) :=
  (contDiffOn_univ.mp (spatial_smooth C X _ isOpen_univ φ.smooth.contDiffOn)).continuous

omit [FiniteDimensional ℝ L] [IsTopologicalGroup G] in
theorem time_continuous : Continuous (time φ.val) :=
  (φ.smooth.fderiv_right (by simp : ∞ + 1 ≤ (∞ : ℕ∞ω))).continuous.clm_apply continuous_const

theorem transpose_continuous : Continuous (φ.transpose C X P) :=
  (φ.space_continuous C X).sub φ.time_continuous

end TimeTest
end Heat

end QINilpotent.PaperI.Estimates
