module

public import QINilpotent.PaperI.ScaleLimit.Extend

/-! The two-variable convergence implies continuity of the deterministic limit. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Filter Topology MeasureTheory
open scoped ENNReal Pointwise

variable {Ω G H M : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] {d : ExpChart H M}

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [TopologicalSpace G] [IsTopologicalGroup G] {e : ExpChart G L}
    {m : ℕ} {D : CentralFiltration d m}
    [FiniteDimensional ℝ M] [IsProbabilityMeasure μ]

namespace Cocycle
variable (F : Cocycle μ G d) {c : ℕ} {C : CentralFiltration e c}
    (P : Split C) (Q : Split D)
variable [FiniteDimensional ℝ L]
variable {F P Q} {Φ : L → M} (s : F.Limit P Q Φ)
namespace Limit
include s

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ M] [IsProbabilityMeasure μ] in
theorem along {I : Type*} {l : Filter I} {n : I → ℕ} (hn : Tendsto n l atTop)
    {u : I → L} {x : L} (hu : Tendsto u l (𝓝 x)) :
    MomentLimit μ l (fun i => F.scaled P Q (dy (n i)) (u i)) (Φ x) :=
  by
    have h := s.atPoint x
    unfold At at h
    exact h.comp (u := fun i => (n i,u i)) (hn.prodMk hu)

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ M] [IsProbabilityMeasure μ] in
theorem fixed (x : L) : MomentLimit μ atTop (fun n => F.scaled P Q (dy n) x) (Φ x) :=
  s.along tendsto_id tendsto_const_nhds

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ M] in
theorem continuous : Continuous Φ := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have t := (show MomentLimit μ _ (fun z : ℕ × L => F.scaled P Q (dy z.1) z.2) (Φ x) from s.atPoint x).dist 1 le_rfl (by simp)
  obtain ⟨pn,hn,py,hy,w⟩ := eventually_prod_iff.mp
    (t.eventually (gt_mem_nhds (half_pos he)))
  filter_upwards [hy] with y h
  have u := ((s.fixed y).sub (MomentLimit.const (Φ x))).norm (p := 1) le_rfl (by simp)
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ (half_lt_self he)
  apply le_of_tendsto u
  filter_upwards [hn] with n hn'
  exact le_of_lt (w hn' h)

end Limit
end Cocycle

end QINilpotent.PaperI.Scaling
