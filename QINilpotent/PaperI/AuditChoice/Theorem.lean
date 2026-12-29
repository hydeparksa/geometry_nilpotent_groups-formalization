module

public import QINilpotent.PaperI.AuditChoice.Tuple

/-! Paper I §21, th:allchoices. Arbitrary ordinary components are read on the original hull alongside all selected entries. -/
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

variable {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]
    (k : Entry e T.shift.koopman Y)

include D C u v in
theorem complete_choices (A : Exhaustion e T.shift.koopman) :
    ∃ (b : Entry e T.shift.koopman (L →ₗ[ℝ] W)) (P : ℕ → Hilbert μ →L[ℝ] Hilbert μ),
      (∀ a, b.constant a = ∫ ω, O.q (T.jet ω a) ∂μ) ∧
      (∀ R (hR : ScalarCuts e T.shift.koopman R) z, T.Primitive R O.p z →
        ∀ j a, b.sequence hR j a = T.secondSeq O.p O.q O.γ z j a) ∧
      ScalarCuts e T.shift.koopman P ∧ Monotone (fun j => (P j).toLinearMap.range) ∧
      let F := b.prod k
      let B := A.values F.field F.constant
      (B : Set ((L →ₗ[ℝ] W) × Y)).Nonempty ∧
      ∀ w y, ((∃ R, T.Joint O k R w y) ↔ (w,y) ∈ B) ∧
        ((w,y) ∈ B ↔ T.Joint O k P w y) ∧
        ((w,y) ∈ B ↔ ∀ l, Summable (A.variation (fun M => (l : Dual ℝ _) (F.field M))) →
          l (w,y) = l F.constant + ∑' i, l (F.field (A.band i))) := by
  obtain ⟨b,hb,q⟩ := T.ordinary_entry D C u v O
  obtain ⟨P,hP,hmono,h⟩ := (b.prod k).scalar_choices A T.shift.stationary C.smooth
  refine ⟨b,P,hb,fun R hR => (q R hR).2,hP,hmono,A.values_nonempty _ _,fun w y => ?_⟩
  simp_rw [T.joint_iff O k q]
  exact ⟨(h _).1,(h _).2,A.mem_values (b.prod k).readable⟩

end QINilpotent.PaperI.Hull.RegularHull
