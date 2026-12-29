module

public import QINilpotent.PaperII.Jumps.Removal

/-! Subtract the steps belonging to all crossings. The adjusted
count is constant on a punctured neighbourhood of every time,
even if several different points cross at that very instant. -/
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
variable [FiniteDimensional ℝ L] [IsIsometricSMul G G]

theorem Covers.adjust (h : Covers E I s A) (inj : Function.Injective fun i => (E i).x)
    (u : Continuous F) (b : Continuous f) (l : LocallyIntegrable ρ μ)
    (z : Local μ F ρ) (o : IsOpen A) (k : IsCompact (closure A)) :
    ∃ a : ℝ, ∀ᶠ r in 𝓝[≠] s,
      Stable μ F ρ A (path P w v r) (a + ∑ j ∈ I, (E j).step r) := by
  classical
  induction I using Finset.induction_on generalizing A with
  | empty =>
    have n : path P w v s ∉ F '' frontier A := by
      rintro ⟨x,m,e⟩
      obtain ⟨j,q,_⟩ := h.active x m e
      exact Finset.notMem_empty j q
    obtain ⟨a,r⟩ := z.away e u o k n
    obtain ⟨_,p⟩ := path_lip P w v
    refine ⟨a,?_⟩
    simp only [Finset.sum_empty,add_zero]
    exact (p.continuous.continuousAt.eventually r.near).filter_mono nhdsWithin_le_nhds
  | @insert j I nj ih =>
    by_cases q : (E j).s = s
    · obtain ⟨B,hB,m,t⟩ := refine_domain e (inter_mem
        ((E j).window.source.mem_nhds (E j).fits.source)
        (h.agrees j (Finset.mem_insert_self _ _) q))
      have y := (domain hB).1
      have sub := t.trans inter_subset_left
      obtain ⟨a,p⟩ := ih (h.remove q inj nj o y m sub) (o.sdiff isClosed_closure)
        (k.of_isClosed_subset isClosed_closure (closure_mono sdiff_subset))
      have g := (E j).restore u b l o k y m sub (fun _ hx => (t (subset_closure hx)).2)
      rw [q] at g
      refine ⟨a,?_⟩
      filter_upwards [p,g] with r hr gr
      rw [Finset.sum_insert nj,add_comm ((E j).step r),← add_assoc]
      exact gr _ hr
    obtain ⟨a,p⟩ := ih (h.ignore q) o k
    refine ⟨a-(E j).step s,?_⟩
    filter_upwards [p,((E j).off (Ne.symm q)).filter_mono nhdsWithin_le_nhds] with r hr gr
    rw [Finset.sum_insert nj,gr,← add_assoc,sub_add_cancel]
    exact hr

end QINilpotent.PaperII.Jumps
