module

public import QINilpotent.PaperI.AuditGauge.Theorem
public import QINilpotent.PaperI.AuditChoice.Theorem

/-! Paper I §21. The logarithm of any prescribed centred weak gauge gives the change used by the stationary construction. -/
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
    (T : RegularHull μ e d)
variable [IsIsometricSMul H H] [IsTopologicalGroup H] [FiniteDimensional ℝ M]
    {m : ℕ} (D : CentralFiltration d m)
    [FiniteDimensional ℝ L] [IsIsometricSMul G G] [IsTopologicalGroup G] {c : ℕ}
    (C : CentralFiltration e c)
    (u : Subdivision G) (v : Subdivision H)
    {b : Ω → M} {w : L → Ω → M} {N : Submodule ℝ M}

include D C u v

theorem weak_representative (hw : WeakLog T.shift.koopman e b w)
    (centred : (∫ ω, b ω ∂μ) ∈ derived d ⊤) (real : T.RealisedBy N b w) :
    ∃ Z : Change e T.shift.koopman d,
      (∀ a, (fun ω => T.jet ω a) =ᵐ[μ] rep (Z.θ a)) ∧
      Realises Z.b b ∧ (∀ a, Realises (Z.d a) (w a)) ∧
      (∀ a, T.changedJet b w a =ᵐ[μ] rep (Z.ψ a)) ∧ Cocycle.Realising N Z := by
  obtain ⟨Q⟩ := split_exists D
  obtain ⟨θ,eq,h,_⟩ := T.marked v D C u
  obtain ⟨Z,rfl,k,g,_⟩ := h.changing D C Q (hw.gauge C.smooth h.strong h.acts.spatial)
  exact ⟨Z,eq,k,T.derivative_real C hw k,T.changed_jet_eq C hw k eq,
    hw.poly.congr (k.unique (rep_real _)),g,(T.realised_iff C hw k eq).mp real,
    k.integral ▸ centred⟩

theorem stationary_of_jet {θ : L →ₗ[ℝ] Values M (Hilbert μ)}
    (eq : ∀ a, (fun ω => T.jet ω a) =ᵐ[μ] rep (θ a)) :
    (T.data v).Marked e T.shift.koopman θ ∧ ∀ a, PolyMoments μ (rep (θ a)) := by
  obtain ⟨θ',q,h,m⟩ := T.marked v D C u
  have he : θ = θ' := LinearMap.ext fun a => LinearMap.ext fun f =>
    Lp.ext ((((rep_real (θ a)).congr (eq a).symm) f).trans
      (((rep_real (θ' a)).congr (q a).symm) f).symm)
  exact he.symm ▸ And.intro h m

theorem weak_least_iff :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ I : LieIdeal ℝ M, (T.data v).Least e T.shift.koopman I.toSubmodule ↔
      T.WeakAttained I.toSubmodule ∧ (∀ J : LieIdeal ℝ M, T.WeakAttained J.toSubmodule → I ≤ J) := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  intro _ _ I
  constructor
  · intro h
    exact ⟨(T.weak_attained_iff D C u v).mpr h.attained,fun J hJ =>
      h.le (fun x _ hy => J.lie_mem hy) ((T.weak_attained_iff D C u v).mp hJ)⟩
  rintro ⟨a,t⟩
  refine ⟨fun _ _ h => I.lie_mem h,(T.weak_attained_iff D C u v).mp a,?_⟩
  exact fun J k h => t ⟨J,fun {x y} hy => k x hy⟩ ((T.weak_attained_iff D C u v).mpr h)

end QINilpotent.PaperI.Hull.RegularHull
