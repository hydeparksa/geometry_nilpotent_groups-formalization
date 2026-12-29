module

public import QINilpotent.PaperI.AuditChoice.Affine
public import QINilpotent.PaperI.AuditCuts.Theorem

/-! Paper I §21. The ordinary entry is the literal prelimit sequence on every common cut. -/
@[expose] public section
namespace QINilpotent.PaperI.Hull.RegularHull
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

open Choices Scaling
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

    (O : Ordinary d V W)

include D C u v in
theorem ordinary_entry :
    ∃ b : Entry e T.shift.koopman (L →ₗ[ℝ] W),
      (∀ a, b.constant a = ∫ ω, O.q (T.jet ω a) ∂μ) ∧
      ∀ P (hP : ScalarCuts e T.shift.koopman P),
        (∃! z, T.Primitive P O.p z) ∧ ∀ z, T.Primitive P O.p z →
          ∀ j a, b.sequence hP j a = T.secondSeq O.p O.q O.γ z j a := by
  obtain ⟨θ,eq,h,_⟩ := T.marked v D C u
  let Z := initial e T.shift.koopman d θ
  let _ := ExpChart.lieRing O.smooth
  let _ := ExpChart.lieAlgebra O.smooth
  have solve (R : ℕ → Space T.shift.koopman) (r : Common e R) :=
    Z.original_primitive O h.stationary D C.smooth r (h.mc D C)
  obtain ⟨R,hR⟩ := h.cuts C
  have any (M : Space T.shift.koopman) (hm : Admissible e M) :
      ∃ z, Plain e M (Z.original O) z := by
    obtain ⟨z,hz,_⟩ := solve _ (cons hm hR)
    exact ⟨z 0,hz 0⟩
  obtain ⟨p,hp,k⟩ := plain_compatible any
  let b : Entry e T.shift.koopman (L →ₗ[ℝ] W) :=
    ⟨Z.B O,fun M => (1/2 : ℝ) • (pair O.γ (p M)).comp (Z.original O),Readable.linear
      (fun a => Readable.smul _ (hp.pair_fixed O.γ (Z.original O a)))⟩
  refine ⟨b,fun a => (T.firstMark_eq eq O.q a).symm,fun P hP => ?_⟩
  have hc := hP.common h.stationary C.smooth
  refine ⟨?_,fun z hz j a => ?_⟩
  · obtain ⟨z,hz,hu⟩ := solve _ hc
    exact ⟨z,(T.primitive_iff eq O hP z).mpr hz,
      fun z' hz' => hu _ ((T.primitive_iff eq O hP z').mp hz')⟩
  have same := (k (hP.space j) (hc.cut j)).unique ((T.primitive_iff eq O hP z).mp hz j) (hc.cut j)
  rw [T.secondSeq_eq eq O]
  change marking (Z.B O) O.γ (p (hP.space j)) (Z.original O) a = _
  rw [same]
  rfl

end QINilpotent.PaperI.Hull.RegularHull
