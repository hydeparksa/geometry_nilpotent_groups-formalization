module

public import QINilpotent.PaperI.ExampleThreshold.Walk

/-! The counterexample in Paper I, Theorem on the growth threshold. The same regular ergodic family realises every shear along one fixed sequence of standard flag cuts. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Pulse
open Module Set Filter Topology
open Heis Contact Real Metric MeasureTheory Paths Heis.Turn
open Contact.Waves (A smoothA)
open scoped NNReal ENNReal

open Examples.Lattice (Ω)
open Cuts Mark
open scoped RealInnerProductSpace
open Threshold (radius radius_one)

open Threshold (Envelope IntegrableGrowth)
open Scaling

structure Counterexample (w : ℝ → ℝ) where
  plan : Threshold.Walk.Plan w 4
  L : Law ⟨plan.a,plan.d,plan.bounded⟩
  z : ℕ → Values Plane (Hilbert L.μ)
  plain : L.PlainAt z

theorem counterexample {w : ℝ → ℝ} (hw : Envelope w) (div : ¬IntegrableGrowth w) :
    Nonempty (Counterexample w) := by
  obtain ⟨plan⟩ := Threshold.Walk.plan hw (by norm_num : (1:ℝ) < 4) div
  obtain ⟨L⟩ := law ⟨plan.a,plan.d,plan.bounded⟩
  obtain ⟨z,hz,_⟩ := L.primitives
  exact ⟨⟨plan,L,z,hz⟩⟩

namespace Counterexample
variable {w : ℝ → ℝ} (U : Counterexample w)

noncomputable def q := U.L.change.qseq O U.z

theorem control : U.L.Control w := U.L.control U.plan.growth

theorem full :
    Threshold.Contact.Every U.q ∧ Threshold.Contact.Different U.L.T.S U.L.family.θ ∧
      U.L.family.F.Least e U.L.T.S ⊤ :=
  U.L.every U.plain U.plan.visits

theorem centre : Tendsto (fun j => U.q j Z) atTop (𝓝 1) :=
  Threshold.Contact.centre U.L.marked U.L.identity U.L.T.common U.plain

theorem limits (r : V →ₗ[ℝ] ℝ) :
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n => (U.q (φ n)).toContinuousLinearMap)
      atTop (𝓝 r.toContinuousLinearMap)) ↔ ∃ l, r = Threshold.Contact.shear l :=
  Threshold.Contact.subsequential_iff U.full.1 U.centre r

theorem stable_zero {M : Type*} [AddCommGroup M] [Module ℝ M] :
    let _ := ExpChart.lieRing C.smooth
    let _ := ExpChart.lieAlgebra C.smooth
    ∀ (A : Piece ⊤ (Mark.second (⊤ : LieIdeal ℝ V)) M)
      (b : FirstMap e (avg U.L.family.θ) (⊤ : LieIdeal ℝ V)),
      residual U.L.T.S U.L.family.θ A C b ⊤ = ⊥ ∧
      stable (residual U.L.T.S U.L.family.θ A C b) = ⊥ :=
  Threshold.Contact.stable_zero U.L.marked (U.L.strict U.control)

end Counterexample

end QINilpotent.PaperI.Examples.Pulse
