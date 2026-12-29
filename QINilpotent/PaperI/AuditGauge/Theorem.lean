module

public import QINilpotent.PaperI.AuditGauge.Field

/-! Paper I, discrepancy ideal. Compare all gauges whose logarithms and weak action derivatives satisfy the polynomial moment bounds, with the transformation law written on the original samples. -/
@[expose] public section
namespace QINilpotent.PaperI.Hull.RegularHull
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling
universe u
variable {Ω L : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {G H M : Type*} [Group G] [MetricSpace G]
    [Group H] [MetricSpace H] [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    {e : ExpChart G L} {d : ExpChart H M}
    (T : RegularHull μ e d)
variable [IsIsometricSMul H H] [IsTopologicalGroup H] [FiniteDimensional ℝ M]
    {m : ℕ} (D : CentralFiltration d m)
    [FiniteDimensional ℝ L] [IsIsometricSMul G G] [IsTopologicalGroup G] {c : ℕ}
    (C : CentralFiltration e c)
    (u : Subdivision G) (v : Subdivision H)
    {b : Ω → M} {w : L → Ω → M} {N : Submodule ℝ M}

include D C u v

theorem weak_attained_iff :
    T.WeakAttained N ↔ (T.data v).Attained e T.shift.koopman N := by
  obtain ⟨Q⟩ := split_exists D
  obtain ⟨θ,eq,h,_⟩ := T.marked v D C u
  constructor
  · rintro ⟨b,w,hw,hb⟩
    have hg := hw.gauge C.smooth h.strong h.acts.spatial
    obtain ⟨Z,rfl,k,_,t⟩ := h.changing D C Q hg
    exact ⟨h.acts,b,Z.ψ,hg,t,(T.realised_iff C hw k eq).mp hb⟩
  rintro ⟨r,b,α,hg,t,k⟩
  obtain ⟨w,hw⟩ := hg.weak C.smooth
  obtain ⟨Z,rfl,rfl,z,_⟩ := h.recover D C Q hg t
  exact ⟨b,w,hw,(T.realised_iff C hw z eq).mpr k⟩

universe w

open Detection in
theorem least_discrepancy (FR : Estimates.Heat.Input.{0,w}) :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∃ I : LieIdeal ℝ M, T.WeakAttained I.toSubmodule ∧
      (∀ J : LieIdeal ℝ M, T.WeakAttained J.toSubmodule → I ≤ J) ∧
      Central I ∧ Detection.fourth I = ⊥ := by
  intro _ _
  obtain ⟨I,h,k⟩ := T.intro_ideal v D C u FR
  exact ⟨I,(T.weak_attained_iff D C u v).mpr h.attained,fun J hJ =>
    h.le (fun x _ hy => J.lie_mem hy) ((T.weak_attained_iff D C u v).mp hJ),k⟩

end QINilpotent.PaperI.Hull.RegularHull
