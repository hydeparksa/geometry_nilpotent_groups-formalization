module

public import QINilpotent.PaperI.TraceHeat.Inversion

/-! The trace equation gives the potential and every mixed row on the full list at the same normalised height. -/
@[expose] public section
namespace QINilpotent.PaperI.Traces
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Loops
universe w
variable {V κ : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype κ]
    {c : ℕ} (F : Geometry.Free.Model V c) (v : Basis (Option κ) ℝ V)
    [MeasurableSpace F.L] [BorelSpace F.L] [MeasurableSpace F.G] [BorelSpace F.G]
    {ν : Measure F.G} [IsHaarMeasure ν] [SFinite ν] [ν.IsMulRightInvariant]
    (hν : IsAddHaarMeasure (ν.map F.e.exp.symm))
    (FR : Heat.Input.{0,w})
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {σ : DyadicLaw F.G} (b : Letters σ F.e (fun j => F.i (v j)) weights)

variable {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    {T : Triple U ℝ} {S : Action F.G (Hilbert μ)} {B : Submodule ℝ U}
    {p : Option κ → U} {g : Dual ℝ U → F.G → Hilbert μ}
    (sys : System S F.e (fun j => F.i (v j)) p T g)
    {l : Dual ℝ U} {s : ℝ} {m : κ → U}

include b hν FR
theorem heat_gain (hf : Boxes μ σ 1 sys.R.f) (span : B ≤ Submodule.span ℝ (range m))
    (trace : l = ∑ j, (T.T (m j)).flip (m j))
    (h : Equation (stratifiedLaw F.H) ν σ (fun j => F.i (v j)) sys.R m l s) :
    Gains F.e ν σ sys.R B l s := by
  let := hν
  exact h.gains F.H span (inversion F v hν FR b sys.R.third.continuous
    (third_box F.H v b sys weights_le hf) rfl (h.cancel trace))

end QINilpotent.PaperI.Traces
