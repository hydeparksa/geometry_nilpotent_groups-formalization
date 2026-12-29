module

public import QINilpotent.PaperI.AuditChoice.Ordinary

/-! The affine description in §21 allows the common domain to be specified solely by coordinate sequences. -/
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

/-- The given ordinary component and the remaining tuple have a single scalar extension. -/
def Joint (P : ℕ → Hilbert μ →L[ℝ] Hilbert μ) (w : L →ₗ[ℝ] W) (y : Y) : Prop :=
  ∃ (h : ScalarCuts e T.shift.koopman P) (z : ℕ → Values V (Hilbert μ)),
    T.Primitive P O.p z ∧ ∃ (U : Submodule ℝ (ℕ → ℝ)) (F : U →ₗ[ℝ] ℝ), converging ≤ U ∧
    (∀ (a : U) r, Tendsto (a : ℕ → ℝ) atTop (𝓝 r) → F a = r) ∧
    ∃ (first : ∀ a (f : Dual ℝ W), (fun j => f (T.secondSeq O.p O.q O.γ z j a)) ∈ U)
      (rest : ∀ l : Dual ℝ Y, (fun j => l (k.sequence h j)) ∈ U),
      (∀ a f, f (w a) = F ⟨_,first a f⟩) ∧ ∀ l, l y = F ⟨_,rest l⟩

omit [IsIsometricSMul H H] [FiniteDimensional ℝ M] [IsIsometricSMul G G] in
theorem joint_iff {b : Entry e T.shift.koopman (L →ₗ[ℝ] W)}
    (hb : ∀ P (hP : ScalarCuts e T.shift.koopman P), (∃! z, T.Primitive P O.p z) ∧
      ∀ z, T.Primitive P O.p z → ∀ j a, b.sequence hP j a = T.secondSeq O.p O.q O.γ z j a)
    (w : L →ₗ[ℝ] W) (y : Y) :
    T.Joint O k P w y ↔ (b.prod k).PartialValue P (w,y) := by
  constructor
  · rintro ⟨h,z,hz,U,F,u,q,first,rest,a,c⟩
    obtain ⟨Λ,ag,ex⟩ := extend_limit U F u q
    refine ((b.prod k).partial_iff h).mpr ⟨Λ,ex,?_⟩
    rw [Entry.prod_value]
    refine Prod.ext (LinearMap.ext fun X => (evalEquiv ℝ W).injective (LinearMap.ext fun l => ?_))
      ((evalEquiv ℝ Y).injective (LinearMap.ext fun l => ?_))
    · change l (b.value h.space Λ X) = l (w X)
      have e := b.value_on (P := h.space) Λ ex (l.comp (LinearMap.applyₗ X))
      change l (b.value h.space Λ X) = Λ (fun j => l (b.sequence h j X)) at e
      simp_rw [(hb _ h).2 z hz] at e
      exact e.trans ((ag ⟨_,first X l⟩).trans (a X l).symm)
    · exact (k.value_on (P := h.space) Λ ex l).trans ((ag ⟨_,rest l⟩).trans (c l).symm)
  intro val
  have h : ScalarCuts e T.shift.koopman P := val.choose
  obtain ⟨Λ,ex,eq⟩ := ((b.prod k).partial_iff h).mp val
  rw [Entry.prod_value,Prod.mk.injEq] at eq
  obtain ⟨z,hz,_⟩ := (hb P h).1
  refine ⟨h,z,hz,⊤,Λ.comp (Submodule.subtype ⊤),le_top,fun a r t => ex _ r t,
    fun _ _ => Submodule.mem_top,fun _ => Submodule.mem_top,fun a f => ?_,fun l => ?_⟩
  · change f (w a) = Λ (fun j => f (T.secondSeq O.p O.q O.γ z j a))
    simp_rw [← eq.1,← (hb _ h).2 z hz]
    exact b.value_on Λ ex (f.comp (LinearMap.applyₗ a))
  rw [← eq.2]
  exact k.value_on Λ ex l

end QINilpotent.PaperI.Hull.RegularHull
