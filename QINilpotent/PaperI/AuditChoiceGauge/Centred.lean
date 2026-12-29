module

public import QINilpotent.PaperI.AuditCompatibility.Representatives

/-! Paper I §§2, 21. Every attained ideal can be attained by an actual weak logarithm centred on the ordinary abelianisation. -/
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

def CentredGauge (N : Set M) (b : Ω → M) (w : L → Ω → M) : Prop :=
  WeakLog T.shift.koopman e b w ∧ (∫ ω, b ω ∂μ) ∈ derived d ⊤ ∧
  ∀ a, ∀ᵐ ω ∂μ, T.changedJet b w a ω - (∫ z, T.changedJet b w a z ∂μ) ∈ N

include D C u v

theorem centred_gauge_iff (ideal : d.ideal N) :
    T.WeakAttained N ↔ ∃ b w, T.CentredGauge N b w := by
  refine ⟨?_,fun ⟨b,w,h,_,q⟩ => ⟨b,w,h,q⟩⟩
  intro ha
  obtain ⟨θ,eq,h,_⟩ := T.marked v D C u
  obtain ⟨Z,rfl,hz⟩ := h.realising D C ideal ((T.weak_attained_iff D C u v).mp ha)
  obtain ⟨w,hw⟩ := (hz.gauge h).weak C.smooth
  refine ⟨rep Z.b,w,hw,?_,(T.realised_iff C hw (rep_real Z.b) eq).mpr hz.attained⟩
  rw [(rep_real Z.b).integral]
  exact hz.centred

theorem canonical_field (hw : WeakLog T.shift.koopman e b w) :
    ∃! ψ : L →ₗ[ℝ] Values M (Hilbert μ),
      ∀ a, T.changedJet b w a =ᵐ[μ] rep (ψ a) := by
  obtain ⟨Q⟩ := split_exists D
  obtain ⟨θ,eq,h,_⟩ := T.marked v D C u
  obtain ⟨Z,rfl,hb,_,_⟩ := h.changing D C Q (hw.gauge C.smooth h.strong h.acts.spatial)
  have he := T.changed_jet_eq C hw hb eq
  refine ⟨Z.ψ,he,?_⟩
  intro χ hχ
  exact LinearMap.ext fun a => LinearMap.ext fun l => Lp.ext
    ((((rep_real (χ a)).congr (hχ a).symm) l).trans
      (((rep_real (Z.ψ a)).congr (he a).symm) l).symm)

end QINilpotent.PaperI.Hull.RegularHull
