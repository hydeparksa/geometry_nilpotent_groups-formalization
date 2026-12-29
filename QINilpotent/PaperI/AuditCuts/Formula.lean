module

public import QINilpotent.PaperI.AuditCuts.Common
public import QINilpotent.PaperI.AuditCuts.Layers
public import QINilpotent.PaperI.RegularHull.Theorem

/-! The two markings computed on the given hull, directly as integrals of the velocity and the cut primitives. -/
@[expose] public section
namespace QINilpotent.PaperI.Hull.RegularHull
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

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

noncomputable def firstMark (p : M →ₗ[ℝ] V) (a : L) : V :=
  ∫ ω, p (T.jet ω a) ∂μ

noncomputable def discrepancy (p : M →ₗ[ℝ] V) (a : L) (ω : Ω) : V :=
  p (T.jet ω a) - T.firstMark p a

noncomputable def secondSeq (p : M →ₗ[ℝ] V) (q : M →ₗ[ℝ] W)
    (γ : V →ₗ[ℝ] V →ₗ[ℝ] W) (z : ℕ → Values V (Hilbert μ)) (j : ℕ) (a : L) : W :=
  (∫ ω, q (T.jet ω a) ∂μ) + (1/2:ℝ) • ∫ ω, γ (rep (z j) ω) (T.discrepancy p a ω) ∂μ

def Primitive (P : ℕ → Hilbert μ →L[ℝ] Hilbert μ)
    (p : M →ₗ[ℝ] V) (z : ℕ → Values V (Hilbert μ)) : Prop :=
  ∀ j (f : Dual ℝ V), P j (z j f) = z j f ∧ ∀ a, ∃ v : Hilbert μ,
    (⇑v =ᵐ[μ] fun ω => f (T.discrepancy p a ω)) ∧ T.shift.koopman.HasD e a (z j f) (P j v)

variable [FiniteDimensional ℝ M]
    {θ : L →ₗ[ℝ] Values M (Hilbert μ)} (eq : ∀ a, (fun ω => T.jet ω a) =ᵐ[μ] rep (θ a))
include eq

theorem firstMark_eq (p : M →ₗ[ℝ] V) (a : L) : T.firstMark p a = p (mean μ (θ a)) :=
  (((rep_real (θ a)).congr (eq a).symm).push p).integral.trans (mean_push p (θ a))

variable [IsTopologicalGroup H] [IsTopologicalGroup G] (O : Ordinary d V W)

omit [FiniteDimensional ℝ W] [IsTopologicalGroup G] in
theorem discrepancy_real (a : L) :
    Realises ((initial e T.shift.koopman d θ).original O a) (T.discrepancy O.p a) := by
  change Realises (push O.p (fluct (θ a))) (fun ω => O.p (T.jet ω a) - T.firstMark O.p a)
  rw [push_fluct,T.firstMark_eq eq]
  exact (((rep_real (θ a)).congr (eq a).symm).push O.p).sub (ones_real _)

omit [FiniteDimensional ℝ W] in
theorem primitive_iff (hP : ScalarCuts e T.shift.koopman P)
    (z : ℕ → Values V (Hilbert μ)) :
    T.Primitive P O.p z ↔
      ∀ j, Plain e (hP.space j) ((initial e T.shift.koopman d θ).original O) (z j) := by
  constructor
  · intro h j f
    refine ⟨(hP.mem _ _).mpr (h j f).1,fun a => ?_⟩
    obtain ⟨v,hv,hd⟩ := (h j f).2 a
    rw [hP.projection,← Lp.ext (hv.trans ((T.discrepancy_real eq O a) f).symm)]
    exact hd
  · intro h j f
    refine ⟨(hP.mem _ _).mp (h j f).1,fun a =>
      ⟨_,(T.discrepancy_real eq O a) f,?_⟩⟩
    rw [← hP.projection]
    exact (h j f).2 a

omit [IsTopologicalGroup G] in
theorem secondSeq_eq (z : ℕ → Values V (Hilbert μ)) (j : ℕ) (a : L) :
    T.secondSeq O.p O.q O.γ z j a = (initial e T.shift.koopman d θ).qseq O z j a := by
  rw [secondSeq,((rep_real (z j)).expectation (T.discrepancy_real eq O a) O.γ).2,
    (((rep_real (θ a)).congr (eq a).symm).push O.q).integral,mean_push]
  rfl

end QINilpotent.PaperI.Hull.RegularHull
