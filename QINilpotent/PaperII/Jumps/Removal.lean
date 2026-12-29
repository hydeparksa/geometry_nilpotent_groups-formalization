module

public import QINilpotent.PaperII.Jumps.Turn

/-! At a fixed time, remove a small closed neighbourhood of one
crossing. The new boundary cannot create another crossing there,
since the centre is alone in its fibre inside the window. -/
@[expose] public section
namespace QINilpotent.PaperII.Jumps
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible Fibres Counts Crossing Swept

variable {G L V : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {P : Horizontal e D V} {F : G → G} {f : G → ℝ} {S : Set G}
    {v : V} {x y : G} {r s t a d : ℝ} {k l C : ℝ≥0}
variable [MeasurableSpace G] [BorelSpace G] {μ : Measure G} {ρ : G → ℝ}
    {U W A B : Set G} {w : G} {τ : G → ℝ}
variable {ι : Type*} {E : ι → Event P v F f w t μ ρ} {I : Finset ι} {j : ι}

structure Covers (E : ι → Event P v F f w t μ ρ) (I : Finset ι) (s : ℝ) (A : Set G) : Prop where
  active : ∀ x ∈ frontier A, F x = path P w v s →
    ∃ j ∈ I, (E j).s = s ∧ x = (E j).x
  agrees : ∀ j ∈ I, (E j).s = s →
    ∀ᶠ x in 𝓝 (E j).x, x ∈ A ↔ x ∈ side f t

variable [DecidableEq ι]

omit [BorelSpace G] in
theorem Covers.ignore (h : Covers E (insert j I) s A) (n : (E j).s ≠ s) : Covers E I s A := by
  refine ⟨?_,fun i hi => h.agrees i (Finset.mem_insert_of_mem hi)⟩
  intro x m b
  obtain ⟨i,p,u,e⟩ := h.active x m b
  exact ⟨i,(Finset.mem_insert.mp p).resolve_left (by rintro rfl; contradiction),u,e⟩

omit [BorelSpace G] in
theorem Covers.remove (h : Covers E (insert j I) s A) (n : (E j).s = s)
    (inj : Function.Injective fun i => (E i).x) (nj : j ∉ I)
    (oa : IsOpen A) (o : IsOpen B) (m : (E j).x ∈ B) (sub : closure B ⊆ (E j).U) :
    Covers E I s (A \ closure B) := by
  have b : F (E j).x = path P w v s := (E j).place.trans (by rw [n])
  have e (x) (hx : x ∈ closure B) (p : F x = path P w v s) : x = (E j).x :=
    Crossing.unique (E j).fits (sub hx) (p.trans b.symm)
  constructor
  · intro x a p
    rw [(oa.sdiff isClosed_closure).frontier_eq] at a
    have r : x ∉ B := closure_minimal
      (show A \ closure B ⊆ Bᶜ from fun _ z t => z.2 (subset_closure t)) o.isClosed_compl a.1
    have l : x ≠ (E j).x := fun u => r (u.symm ▸ m)
    have v : x ∉ closure B := fun z => l (e x z p)
    have w : x ∈ frontier A := by
      rw [oa.frontier_eq]
      exact ⟨closure_mono sdiff_subset a.1,fun t => a.2 ⟨t,v⟩⟩
    obtain ⟨i,h,q,z⟩ := h.active x w p
    exact ⟨i,(Finset.mem_insert.mp h).resolve_left (by rintro rfl; contradiction),q,z⟩
  intro i hi y
  have z : (E i).x ∉ closure B := fun m =>
    nj ((inj (e _ m ((E i).place.trans (by rw [y])))) ▸ hi)
  filter_upwards [h.agrees i (Finset.mem_insert_of_mem hi) y,
    isClosed_closure.isOpen_compl.mem_nhds z] with x a m
  exact ⟨fun p => a.mp p.1,fun p => ⟨a.mpr p,m⟩⟩

end QINilpotent.PaperII.Jumps
