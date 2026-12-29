module

public import QINilpotent.PaperII.Counts.Stable

/-! A local splitting of the integrand at all fibres over a
neighbourhood gives addition of the two stable counts there. -/
@[expose] public section
namespace QINilpotent.PaperII.Counts
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible Fibres

variable {G : Type*} [MetricSpace G]
    {F : G → G} {x y : G} {s U W K A B : Set G}
    [MeasurableSpace G] [BorelSpace G] {μ ν : Measure G} {r p b : G → ℝ} {a d M : ℝ}

theorem supported (l : LocallyIntegrable r μ) (k : IsCompact (closure U))
    (o : IsOpen U) : Integrable (U.indicator r) μ :=
  (integrable_indicator_iff o.measurableSet).mpr
    ((l.integrableOn_isCompact k).mono_set subset_closure)

theorem Stable.combine (h : Stable μ F r B y a) (j : Stable μ F r U y d)
    (u : Continuous F) (i : Integrable (B.indicator r) μ) (l : Integrable (U.indicator r) μ)
    (p : Prop) [Decidable p]
    (e : ∀ᶠ z in 𝓝 y, ∀ x, F x = z →
      A.indicator r x = B.indicator r x + if p then U.indicator r x else 0) :
    Stable μ F r A y (a + if p then d else 0) := by
  obtain ⟨W,t,f⟩ := h
  obtain ⟨V,b,g⟩ := j
  refine ⟨_,inter_mem (inter_mem t b) e,fun K k s => ?_⟩
  have v := f k ((s.trans inter_subset_left).trans inter_subset_left)
  have w := g k ((s.trans inter_subset_left).trans inter_subset_right)
  have z : (fun x => A.indicator r x) =ᵐ[μ.restrict (F ⁻¹' K)]
      fun x => B.indicator r x + if p then U.indicator r x else 0 := by
    filter_upwards [ae_restrict_mem (k.measurableSet.preimage u.measurable)] with x m
    exact (s m).2 x rfl
  rw [integral_congr_ae z]
  by_cases q : p
  · simp only [q,ite_true,integral_add i.integrableOn l.integrableOn,v,w,add_mul]
  simp only [q,ite_false,add_zero,v]

omit [MeasurableSpace G] [BorelSpace G] in
theorem neighbourhood (u : Continuous F) (w : Window F U W) (m : y ∈ W)
    (o : IsOpen B) (h : ∀ x ∈ U, F x = y → x ∈ B) :
    ∀ᶠ z in 𝓝 y, ∀ x ∈ U, F x = z → x ∈ B := by
  have k := (w.compact.diff o).image u
  have n : y ∉ F '' (closure U \ B) := by
    rintro ⟨x,⟨a,b⟩,rfl⟩
    by_cases q : x ∈ U
    · exact b (h x q rfl)
    exact w.avoids x (w.source.frontier_eq.symm ▸ show x ∈ closure U \ U from ⟨a,q⟩) m
  filter_upwards [k.isClosed.isOpen_compl.mem_nhds n] with z d x a e
  exact by_contra fun b => d ⟨x,⟨subset_closure a,b⟩,e⟩

theorem Stable.trim (h : Stable μ F r (A \ closure B) y a) (j : Constant μ F r U W d)
    (w : Window F U W) (u : Continuous F) (l : LocallyIntegrable r μ)
    (o : IsOpen A) (k : IsCompact (closure A)) (sub : closure B ⊆ U) (m : y ∈ W)
    (p : Prop) [Decidable p]
    (e : ∀ᶠ z in 𝓝 y, ∀ x ∈ U, F x = z → x ∈ B ∧ (x ∈ A ↔ p)) :
    Stable μ F r A y (a + if p then d else 0) := by
  have t := supported l (k.of_isClosed_subset isClosed_closure
    (closure_mono (sdiff_subset (s := A) (t := closure B)))) (o.sdiff isClosed_closure)
  refine h.combine (j.stable w.source.measurableSet (w.target.mem_nhds m)) u t
    (supported l w.compact w.source) p ?_
  filter_upwards [e] with z g x hx
  by_cases b : x ∈ U
  · obtain ⟨b',eq⟩ := g x b hx
    by_cases q : p <;> simp [indicator,b,subset_closure b',eq,q]
  have n : x ∉ closure B := mt (@sub x) b
  have eq : x ∈ A \ closure B ↔ x ∈ A := ⟨fun h => h.1,fun h => ⟨h,n⟩⟩
  simp only [indicator_of_notMem b,ite_self,add_zero]
  by_cases a : x ∈ A
  · rw [indicator_of_mem a,indicator_of_mem (eq.mpr a)]
  rw [indicator_of_notMem a,indicator_of_notMem (mt eq.mp a)]

end QINilpotent.PaperII.Counts
