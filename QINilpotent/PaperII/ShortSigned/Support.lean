module

public import QINilpotent.PaperII.ShortSigned.Constant

/-! A compactly supported signed integral of non-zero mass remains non-zero on some measurable subset of every neighbourhood of a suitable value of a continuous label. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff

theorem signed_support {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] {μ : Measure X}
    {S : Set X} {f : X → ℝ} {b : X → Y} (k : IsCompact S)
    (supp : Function.support f ⊆ S) (n : (∫ x, f x ∂μ) ≠ 0) (c : Continuous b) :
    ∃ x ∈ S, ∀ U, IsOpen U → b x ∈ U →
      ∃ t, MeasurableSet t ∧ t ⊆ U ∧ (∫ x in b ⁻¹' t, f x ∂μ) ≠ 0 := by
  classical
  by_contra! h
  have int : Integrable f μ := by
    by_contra z
    exact n (integral_undef z)
  choose U o v zero using fun x : S => h x.val x.property
  obtain ⟨l,cover⟩ := (k.image c).elim_finite_subcover U o
    (by rintro _ ⟨x,hx,rfl⟩;exact mem_iUnion.mpr ⟨⟨x,hx⟩,v _⟩)
  have cut (l : Finset S) (t : Set Y) (m : MeasurableSet t) (u : t ⊆ ⋃ x ∈ l, U x) :
      (∫ x in b ⁻¹' t, f x ∂μ) = 0 := by
    induction l using Finset.induction_on generalizing t with
    | empty =>
      simp at u
      simp [u]
    | @insert x l _ ih =>
      rw [Finset.set_biUnion_insert] at u
      have j := ih (t \ U x) (m.diff (o x).measurableSet) (sdiff_subset_iff.mpr u)
      have z := zero x (t ∩ U x) (m.inter (o x).measurableSet) inter_subset_right
      have eq : b ⁻¹' t = (b ⁻¹' (t \ U x)) ∪ (b ⁻¹' (t ∩ U x)) := by
        ext y
        simp only [mem_preimage,mem_union,mem_inter_iff,Set.mem_sdiff]
        tauto
      rw [eq,setIntegral_union _ ((m.inter (o x).measurableSet).preimage c.measurable)
        int.integrableOn int.integrableOn,j,z,zero_add]
      exact Set.disjoint_left.mpr fun y hy h => hy.2 h.2
  have z := cut l _ (isOpen_biUnion (s := (l : Set S)) fun i _ => o i).measurableSet Subset.rfl
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    by_contra hz
    exact hx (cover (mem_image_of_mem b (supp hz))))] at z
  exact n z

end QINilpotent.PaperII.Short
