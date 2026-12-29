module

public import QINilpotent.PaperI.AuditGauge.Rows
public import QINilpotent.PaperI.RegularHull.Theorem

/-! The transformed velocity in the definition of attainment equals the logarithmic derivative obtained from a weak logarithm. -/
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

noncomputable def changedJet (b : Ω → M) (w : L → Ω → M) (a : L) (ω : Ω) : M :=
  d.Ad (d.exp (b ω))⁻¹ (T.jet ω a) + d.dexp (b ω) (w a ω)

def RealisedBy (N : Submodule ℝ M) (b : Ω → M) (w : L → Ω → M) : Prop :=
  ∀ a, ∀ᵐ ω ∂μ, T.changedJet b w a ω - (∫ z, T.changedJet b w a z ∂μ) ∈ N

def WeakAttained (N : Submodule ℝ M) : Prop :=
  ∃ b w, WeakLog T.shift.koopman e b w ∧ T.RealisedBy N b w

variable {Z : Change e T.shift.koopman d}
    (h : WeakLog T.shift.koopman e b w) (hb : Realises Z.b b)
    (eq : ∀ a, (fun ω => T.jet ω a) =ᵐ[μ] rep (Z.θ a))
include C h hb
omit [IsIsometricSMul G G] [IsIsometricSMul H H]

theorem derivative_real (a : L) : Realises (Z.d a) (w a) := by
  obtain ⟨q,hq⟩ := (realise (w a) (fun f => (h.deriv a).all.linear f 2 (by simp))).exists
  have t : Z.d a = q := by
    apply LinearMap.ext
    intro f
    exact HasDerivAt.unique (Z.log_deriv a f)
      ((h.row hb hq f).toStrong T.strong C.smooth)
  exact t.symm ▸ hq

include eq

theorem changed_jet_eq (a : L) : T.changedJet b w a =ᵐ[μ] rep (Z.ψ a) := by
  filter_upwards [Z.gauged a,eq a,hb.unique (rep_real Z.b),
    (T.derivative_real C h hb a).unique (rep_real _)] with ω k l m n
  rw [k,Mark.gauge,changedJet,l,m,n,d.neg]

theorem realised_iff : T.RealisedBy N b w ↔ Cocycle.Concentrated N Z.ψ := by
  apply forall_congr'
  intro a
  have k := T.changed_jet_eq C h hb eq a
  rw [integral_congr_ae k,(rep_real (Z.ψ a)).integral]
  exact eventually_congr (k.mono fun ω hw => by rw [hw])

end QINilpotent.PaperI.Hull.RegularHull
