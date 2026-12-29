module

public import QINilpotent.PaperI.AuditThreshold.Readings

/-! Paper I §20, the common limit and the rate for actual velocity integrals, under an asymptotic bound on the ordinary error. -/
@[expose] public section
namespace QINilpotent.PaperI.Hull.RegularHull
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

open Threshold Scaling
universe u
variable {Ω L : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {G H M : Type*} [Group G] [MetricSpace G]
    [Group H] [MetricSpace H] [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    {e : ExpChart G L} {d : ExpChart H M}
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (T : RegularHull μ e d)
    {P : ℕ → Hilbert μ →L[ℝ] Hilbert μ}
variable [IsIsometricSMul H H] [IsTopologicalGroup H] [FiniteDimensional ℝ M]
    {m : ℕ} (D : CentralFiltration d m)
    [FiniteDimensional ℝ L] [IsIsometricSMul G G] [IsTopologicalGroup G] {c : ℕ}
    (C : CentralFiltration e c)
    (u : Subdivision G) (v : Subdivision H)
    (O : Ordinary d V W) {w : ℝ → ℝ}

structure Readings (O : Ordinary d V W) (w : ℝ → ℝ)
    (Q : (ℕ → Values V (Hilbert μ)) → ℕ → L →L[ℝ] W) : Prop where
  formula : ∀ z j a, Q z j a = T.secondSeq O.p O.q O.γ z j a
  exists_unique : ∀ P, ScalarCuts e T.shift.koopman P → ∃! z, T.Primitive P O.p z
  converges : IntegrableGrowth w → ∃ A : L →L[ℝ] W, ∀ P, ScalarCuts e T.shift.koopman P →
    ∀ z, T.Primitive P O.p z → Tendsto (Q z) atTop (𝓝 A)
  rate : ∀ (ι : Type) [Fintype ι] (J : Flag e T.shift.koopman ι),
    let P := fun j => (J.cuts T.strong j).P
    ScalarCuts e T.shift.koopman P ∧ ∀ z, T.Primitive P O.p z →
      ∃ B : ℝ, 0 ≤ B ∧ ∀ j, ‖Q z j‖ ≤ B * budget w j

include D C u v in
theorem threshold (hw : Envelope w) (h : T.Growth O.p w) : ∃ Q, T.Readings O w Q := by
  obtain ⟨θ,eq,k,_⟩ := T.marked v D C u
  have bound : MetricBound O e (T.data v) θ w := by
    have hh := Growth.global T h hw
    have eg (g : G) : T.ordinaryError O.p g = error O e (T.data v) θ g := by
      funext ω
      rw [ordinaryError,T.firstMark_eq eq]
      rfl
    simp_rw [eg] at hh
    exact hh
  have pos := positive D C O hw k bound
  let X := initial e T.shift.koopman d θ
  refine ⟨fun z j => (X.qseq O z j).toContinuousLinearMap,
    fun z j a => (T.secondSeq_eq eq O z j a).symm,?_,?_,?_⟩
  · intro P hP
    obtain ⟨z,hz,uniq⟩ := pos.primitive _ (hP.common T.shift.stationary C.smooth)
    exact ⟨z,(T.primitive_iff eq O hP z).mpr hz,
      fun z' hz' => uniq _ ((T.primitive_iff eq O hP z').mp hz')⟩
  · intro hw
    obtain ⟨A,hA⟩ := pos.converges hw
    exact ⟨A,fun P hP z hz =>
      hA _ (hP.common T.shift.stationary C.smooth) z ((T.primitive_iff eq O hP z).mp hz)⟩
  · intro ι _ J
    obtain ⟨hJ,f⟩ := pos.rate ι J
    exact ⟨hJ.scalarCuts T.shift.stationary,
      fun z hz => f z ((T.primitive_space O eq _ z).mp hz)⟩

end QINilpotent.PaperI.Hull.RegularHull
