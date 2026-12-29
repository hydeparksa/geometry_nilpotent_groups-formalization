module

public import QINilpotent.PaperII.Crossing.Trace

/-! Compact pieces may be chosen disjoint and countable, up to a
null set. We will apply this to pieces on which the inverse is
single-valued and the sign of a transverse crossing is fixed. -/
@[expose] public section
namespace QINilpotent.PaperII.Crossing
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible Fibres Swept

variable {G : Type*} [MetricSpace G] [MeasurableSpace G] [BorelSpace G] {K : Set G}
    {μ : Measure G} [SFinite μ]

theorem packing (k : MeasurableSet K) {P : Set G → Prop}
    (h : ∀ A ⊆ K, MeasurableSet A → 0 < μ A →
      ∃ C ⊆ A, IsCompact C ∧ 0 < μ C ∧ P C) :
    ∃ B : Set (Set G), B.Countable ∧ B.Pairwise Disjoint ∧
      (∀ C ∈ B, C ⊆ K ∧ IsCompact C ∧ P C) ∧ ∀ᵐ x ∂μ, x ∈ K → ∃ C ∈ B, x ∈ C := by
  let S := {B : Set (Set G) | B.Pairwise Disjoint ∧
    ∀ C ∈ B, C ⊆ K ∧ IsCompact C ∧ 0 < μ C ∧ P C}
  have c : ∃ B, Maximal (fun x => x ∈ S) B := by
    refine zorn_subset S fun b m z => ⟨⋃₀ b,⟨?_,?_⟩,fun _ => subset_sUnion_of_mem⟩
    · rintro C ⟨I,i,u⟩ D ⟨J,j,v⟩ n
      rcases z.total i j with r|r
      · exact (m j).1 (r u) v n
      · exact (m i).1 u (r v) n
    · rintro C ⟨I,i,u⟩
      exact (m i).2 C u
  obtain ⟨B,hB⟩ := c
  have b := hB.1.1
  have a := hB.1.2
  have count : B.Countable := by
    have t := countable_meas_pos_of_disjoint_iUnion (μ := μ) (As := fun C : B => C.val)
      (fun C => (a _ C.property).2.1.measurableSet) (fun C D n =>
        b C.property D.property (fun e => n (Subtype.ext e)))
    refine (t.image (fun C : B => C.val)).mono ?_
    intro C u
    exact ⟨⟨C,u⟩,(a C u).2.2.1,rfl⟩
  refine ⟨B,count,b,fun C u => ⟨(a C u).1,(a C u).2.1,(a C u).2.2.2⟩,?_⟩
  have n : μ (K \ ⋃₀ B) = 0 := by
    by_contra q
    obtain ⟨C,u,v,w,p⟩ := h _ sdiff_subset
      (k.diff (MeasurableSet.sUnion count (fun C t => (a C t).2.1.measurableSet)))
      (pos_iff_ne_zero.mpr q)
    have d : insert C B ∈ S := by
      refine ⟨pairwise_insert_of_symm.mpr ⟨b,?_⟩,?_⟩
      · exact fun D t _ => disjoint_left.mpr fun x l r => (u l).2 ⟨D,t,r⟩
      · rintro D (rfl|l)
        · exact ⟨u.trans sdiff_subset,v,w,p⟩
        · exact a D l
    have y : C ∈ B := (hB.eq_of_le d (subset_insert _ _)).symm ▸ mem_insert _ _
    obtain ⟨x,l⟩ := nonempty_of_measure_ne_zero w.ne'
    exact (u l).2 ⟨C,y,l⟩
  simp only [ae_iff,not_forall,exists_prop]
  exact n

variable [InnerRegular μ]
omit [BorelSpace G] [SFinite μ]

theorem keep {p : G → Prop} (m : MeasurableSet K) (n : 0 < μ K)
    (h : ∀ᵐ x ∂μ, x ∈ K → p x) :
    ∃ C ⊆ K, IsCompact C ∧ 0 < μ C ∧ ∀ x ∈ C, p x := by
  obtain ⟨N,u,w,z⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  obtain ⟨C,c,b,t⟩ := (m.diff w).exists_lt_isCompact (by rwa [measure_sdiff_null z])
  refine ⟨C,c.trans sdiff_subset,b,t,fun x k => of_not_not fun d => ?_⟩
  exact (c k).2 (u (fun a => d (a (c k).1)))

theorem select {ι : Type*} [Countable ι] {p : ι → G → Prop}
    (n : 0 < μ K) (h : ∀ᵐ x ∂μ, x ∈ K → ∃ j, p j x)
    (q : ∀ j, MeasurableSet {x ∈ K | p j x}) :
    ∃ j, ∃ C ⊆ K, IsCompact C ∧ 0 < μ C ∧ ∀ x ∈ C, p j x := by
  have t : ∃ j, 0 < μ {x ∈ K | p j x} := by
    by_contra! r
    have d : ∀ j, ∀ᵐ x ∂μ, ¬(x ∈ K ∧ p j x) := fun j =>
      ae_iff.mpr (by simpa only [not_not] using nonpos_iff_eq_zero.mp (r j))
    apply n.ne'
    have w : ∀ᵐ x ∂μ, x ∉ K := by
      filter_upwards [h,ae_all_iff.mpr d] with x a b hx
      obtain ⟨j,hj⟩ := a hx
      exact b j ⟨hx,hj⟩
    simpa [ae_iff] using w
  obtain ⟨j,b⟩ := t
  obtain ⟨C,c,v,w⟩ := (q j).exists_lt_isCompact b
  exact ⟨j,C,fun _ a => (c a).1,v,w,fun _ a => (c a).2⟩

end QINilpotent.PaperII.Crossing
