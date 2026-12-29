module

public import QINilpotent.PaperII.Minimal.Essential

/-! The essential support of an assignment. A partition into finitely many
events with disjoint essential supports is constant on a connected group.
The events need not have chosen measurable representatives. -/
@[expose] public section
namespace QINilpotent.PaperII.Assignment
open Module Filter Topology Set Metric MeasureTheory Measure NNReal
open scoped ContDiff

open TopologicalSpace

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X} {S : X → Prop}

def essential (μ : Measure X) (S : X → Prop) : Set X :=
  {x | ∀ U ∈ 𝓝 x, ∃ᶠ y in ae μ, S y ∧ y ∈ U}

theorem essential_closed : IsClosed (essential μ S) := by
  apply isClosed_of_closure_subset
  intro x hx U hU
  obtain ⟨O,ho,op,hxO⟩ := mem_nhds_iff.mp hU
  obtain ⟨y,hy,h⟩ := mem_closure_iff_nhds.mp hx O (op.mem_nhds hxO)
  exact h U (mem_of_superset (op.mem_nhds hy) ho)

theorem essential_subset {T : Set X} (hc : IsClosed T) (ha : ∀ᵐ x ∂μ, S x → x ∈ T) :
    essential μ S ⊆ T := by
  intro x hx
  by_contra hn
  obtain ⟨y,⟨hs,hy⟩,h⟩ := ((hx Tᶜ (hc.isOpen_compl.mem_nhds hn)).and_eventually ha).exists
  exact hy (h hs)

theorem ae_essential_mem [SecondCountableTopology X] (μ : Measure X) (S : X → Prop) :
    ∀ᵐ x ∂μ, S x → x ∈ essential μ S := by
  obtain ⟨B,hB,_,basis⟩ := exists_countable_basis X
  have full : ∀ᵐ x ∂μ, ∀ U ∈ B, S x ∧ x ∈ U → ∃ᶠ y in ae μ, S y ∧ y ∈ U := by
    apply (ae_ball_iff hB).mpr
    intro U _
    by_cases h : ∃ᶠ y in ae μ, S y ∧ y ∈ U
    · exact Eventually.of_forall fun _ _ => h
    · exact (not_frequently.mp h).mono fun _ hn hx => (hn hx).elim
  filter_upwards [full] with x hx
  intro hs U hU
  obtain ⟨T,ht,mem,sub⟩ := basis.mem_nhds_iff.mp hU
  exact (hx T ht ⟨hs,mem⟩).mono fun y hy => ⟨hy.1,sub hy.2⟩

theorem single_event [SecondCountableTopology X] [ConnectedSpace X] [IsOpenPosMeasure μ]
    {ι : Type*} {t : Set ι} {S : ι → X → Prop} (ht : t.Finite)
    (ha : ∀ᵐ x ∂μ, ∃ i ∈ t, S i x)
    (uniq : ∀ i ∈ t, ∀ j ∈ t, ∀ x ∈ essential μ (S i), x ∈ essential μ (S j) → i = j) :
    ∃ i ∈ t, ∀ᵐ x ∂μ, S i x := by
  have full : ∀ᵐ x ∂μ, ∃ i ∈ t, S i x ∧ x ∈ essential μ (S i) := by
    have mem : ∀ᵐ x ∂μ, ∀ i ∈ t, S i x → x ∈ essential μ (S i) :=
      (ae_ball_iff ht.countable).mpr fun i _ => ae_essential_mem μ (S i)
    filter_upwards [ha,mem] with x hx h
    obtain ⟨i,hi,hx⟩ := hx
    exact ⟨i,hi,hx,h i hi hx⟩
  have cover (x : X) : ∃ i ∈ t, x ∈ essential μ (S i) := by
    have d : Dense (⋃ i ∈ t, essential μ (S i)) := by
      apply dense_of_ae (μ := μ)
      filter_upwards [full] with x hx
      obtain ⟨i,hi,_,hx⟩ := hx
      exact mem_iUnion₂.mpr ⟨i,hi,hx⟩
    have c := ht.isClosed_biUnion (f := fun i => essential μ (S i)) fun _ _ => essential_closed
    obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp (c.closure_eq ▸ d x)
    exact ⟨i,hi,hx⟩
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨i,hi,hx⟩ := cover x
  have eq : (essential μ (S i))ᶜ = ⋃ j ∈ t \ {i}, essential μ (S j) := by
    ext y
    rw [mem_iUnion₂]
    constructor
    · intro hy
      obtain ⟨j,hj,h⟩ := cover y
      exact ⟨j,⟨hj,fun e => hy ((show j = i from e) ▸ h)⟩,h⟩
    · rintro ⟨j,⟨hj,ne⟩,h⟩ hy
      exact ne (uniq j hj i hi y h hy)
  have hc : IsClopen (essential μ (S i)) :=
    ⟨essential_closed,isClosed_compl_iff.mp (by
      rw [eq]
      exact ht.sdiff.isClosed_biUnion fun _ _ => essential_closed)⟩
  refine ⟨i,hi,?_⟩
  filter_upwards [full] with y hy
  obtain ⟨j,hj,h,hy⟩ := hy
  have hi' : y ∈ essential μ (S i) := hc.eq_univ ⟨x,hx⟩ ▸ mem_univ y
  exact uniq j hj i hi y hy hi' ▸ h

end QINilpotent.PaperII.Assignment
