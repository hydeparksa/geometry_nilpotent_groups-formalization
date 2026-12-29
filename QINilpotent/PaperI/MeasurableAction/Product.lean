module

public import QINilpotent.PaperI.MeasurableAction.Slices

/-! Prove measurability on rectangles, then pass to complements and countable disjoint unions. -/
@[expose] public section
namespace QINilpotent.PaperI.Hull
open Module Set
open Filter Topology MeasureTheory Metric
open Cuts Mark
open scoped Pointwise ENNReal RealInnerProductSpace

variable {Ω G : Type*} [MeasurableSpace Ω] [MeasurableSpace G]
    (μ : Measure Ω) [IsFiniteMeasure μ] (c : ℝ)
    {s t : Set (G × Ω)}

theorem slice_eq (hs : MeasurableSet s) (ht : MeasurableSet t) (h : s = t) :
    slice μ c hs = slice μ c ht := by
  subst t
  rfl

theorem slice_smeas (hs : MeasurableSet s) : StronglyMeasurable (slice μ c hs) := by
  induction s, hs using MeasurableSpace.induction_on_inter generateFrom_prod.symm isPiSystem_prod with
  | empty =>
    rw [slice_empty]
    exact stronglyMeasurable_const
  | basic s hs =>
    obtain ⟨a,ha,b,hb,rfl⟩ := hs
    have eq : slice μ c (MeasurableSet.prod ha hb) =
        a.indicator (fun _ => indicatorConstLp 2 hb (measure_ne_top μ _) c) := by
      funext g
      apply Lp.ext
      by_cases hg : g ∈ a
      · rw [indicator_of_mem hg]
        apply indicatorConstLp_coeFn.trans
        rw [show Prod.mk g ⁻¹' a ×ˢ b = b by ext y; simp [hg]]
        exact indicatorConstLp_coeFn.symm
      · rw [indicator_of_notMem hg]
        apply indicatorConstLp_coeFn.trans
        rw [show Prod.mk g ⁻¹' a ×ˢ b = ∅ by ext y; simp [hg],indicator_empty]
        exact (Lp.coeFn_zero _ _ _).symm
    rw [eq]
    exact stronglyMeasurable_const.indicator ha
  | compl t ht ih =>
    have h := slice_union μ c ht.compl ht disjoint_compl_left
    rw [eq_sub_iff_add_eq.mpr h.symm]
    have aux (q : Set (G × Ω)) (hq : MeasurableSet q) (e : q = univ) :
        StronglyMeasurable (slice μ c hq) := by
      subst q
      exact stronglyMeasurable_const (b := indicatorConstLp 2
        (MeasurableSet.univ (α := Ω)) (measure_ne_top μ _) c)
    exact (aux _ _ (compl_union_self t)).sub ih
  | iUnion f fd fm ih =>
    let U (n : ℕ) := ⋃ i < n, f i
    have um (n : ℕ) : MeasurableSet (U n) :=
      MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => fm i
    have mono : Monotone U := fun _ _ h => iUnion₂_mono' fun i hi => ⟨i,hi.trans_le h,Subset.rfl⟩
    have fin (n : ℕ) : StronglyMeasurable (slice μ c (um n)) := by
      induction n with
      | zero =>
        have eq : U 0 = ∅ := by simp [U]
        rw [slice_eq μ c (um 0) MeasurableSet.empty eq,slice_empty]
        exact stronglyMeasurable_const
      | succ n h =>
        have hd : Disjoint (U n) (f n) := disjoint_iUnion_left.mpr fun i =>
          disjoint_iUnion_left.mpr fun hi => fd (Nat.ne_of_lt hi)
        rw [slice_eq μ c (um (n+1)) ((um n).union (fm n)) (biUnion_lt_succ f n),
          slice_union μ c (um n) (fm n) hd]
        exact h.add (ih n)
    have h := stronglyMeasurable_of_tendsto atTop fin (slice_mono_limit μ c mono um)
    rwa [slice_eq μ c (MeasurableSet.iUnion um) (MeasurableSet.iUnion fm)
      (biUnion_lt_eq_iUnion (s := f))] at h

end QINilpotent.PaperI.Hull
