module

public import QINilpotent.PaperII.Crossing.Sign
public import QINilpotent.PaperII.Crossing.Section

/-! All points of a positive compact patch can be placed in one
centred window. This uses the countable family of §8. -/
@[expose] public section
namespace QINilpotent.PaperII.Crossing
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible Fibres Swept

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}
    [FiniteDimensional ℝ L] {F : G → G}
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    [FiniteDimensional ℝ V]
    {x : G} {v : V} {s U W : Set G} {a b f g : G → ℝ} {Y : G → V}
    {k l : ℝ≥0} {p : ℕ → G → ℝ}
    {K : Set G} {r t u : ℝ} {w : G} {C : ℝ≥0}
    {S : Set G} {d ε : ℝ}

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [LocallyCompactSpace G]
  [IsIsometricSMul G G] [FiniteDimensional ℝ V] [FiniteDimensional ℝ L]
  [IsTopologicalGroup G] [Group G] in
theorem unique (h : Fits F U W x) (m : w ∈ U) (t : F w = F x) : w = x := by
  obtain ⟨_,u⟩ := h.controls
  have b := u w m
  rw [t,dist_self,mul_zero] at b
  exact dist_le_zero.mp b

omit [SecondCountableTopology G] [LocallyCompactSpace G]
  [IsIsometricSMul G G] [FiniteDimensional ℝ V] [FiniteDimensional ℝ L]
  [IsTopologicalGroup G] [Group G] in
theorem centred (u : Continuous F) (w : Window F U W) : MeasurableSet {x | Fits F U W x} := by
  let S (n : ℕ) := {x | ∀ y ∈ U, dist y x ≤ n * dist (F y) (F x)}
  have e : {x | Fits F U W x} = U ∩ F ⁻¹' W ∩ ⋃ n, S n := by
    ext x
    constructor
    · rintro ⟨h,p,C,t⟩
      obtain ⟨n,d⟩ := exists_nat_ge C
      exact ⟨⟨h,p⟩,mem_iUnion.mpr ⟨n,fun y a =>
        (t y a).trans (mul_le_mul_of_nonneg_right d dist_nonneg)⟩⟩
    rintro ⟨⟨a,b⟩,t⟩
    obtain ⟨n,h⟩ := mem_iUnion.mp t
    exact ⟨a,b,n,h⟩
  rw [e]
  exact (w.source.measurableSet.inter (w.target.measurableSet.preimage u.measurable)).inter
    (MeasurableSet.iUnion fun n => (closed_bound u U n).measurableSet)

omit [FiniteDimensional ℝ V] in
theorem one_window (e : ExpChart G L) (u : LocallyLipschitz F)
    (m : MeasurableSet K) (p : 0 < μ K) (z : ∀ x ∈ K, pansuAt D F x ∧ signed e D F x ≠ 0) :
    ∃ U W, Window F U W ∧ ∃ C ⊆ K, IsCompact C ∧ 0 < μ C ∧ ∀ x ∈ C, Fits F U W x := by
  have : Countable (pairs e F) := (pairs_countable e F).to_subtype
  have b : ∀ᵐ x ∂μ, x ∈ K → ∃ j : pairs e F, Fits F j.val.1 j.val.2 x :=
    .of_forall fun x h => cover e u.continuous (red_center u (z x h).1 (z x h).2)
  obtain ⟨j,h⟩ := select p b (fun j => m.inter (centred u.continuous j.property.2))
  exact ⟨_,_,j.property.2,h⟩

theorem flux_local (H : Stratified e D i c) (μ : Measure G) [IsHaarMeasure μ]
    (l : LocallyLipschitz F) (b : Weak.smooth e f) (v : V) :
    LocallyIntegrable (flux H F f v) μ := by
  have m := field_local H (H.cofactor_field μ l v) (local_smooth H b)
  simp_rw [diff_smooth H.smooth i b] at m
  exact m

theorem speed_measurable (H : Stratified e D i c) (μ : Measure G) [IsHaarMeasure μ]
    (l : LocallyLipschitz F) (b : Weak.smooth e f) (v : V) :
    AEMeasurable (speed H F f v) μ :=
  (signed_local H μ l).aestronglyMeasurable.aemeasurable.inv.mul
    (flux_local H μ l b v).aestronglyMeasurable.aemeasurable

end QINilpotent.PaperII.Crossing
