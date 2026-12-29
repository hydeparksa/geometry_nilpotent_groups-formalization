module

public import QINilpotent.PaperI.ExampleStrips.Asymptotic

/-! The examples of Paper I §19. The ordinary cut limit at the endpoint differs from the modified one. Every example has full least ideal and each positive exponent gives zero stable space. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Strips
open Module Set Filter Topology
open Heis Contact Paths MeasureTheory Cuts Mark Real
open Threshold.Strips (Law)
open scoped RealInnerProductSpace ENNReal NNReal

open Scaling

namespace Sample
variable {a : ℝ} (U : Sample a)


theorem alternative : ∃ J : ℕ → Space U.P.L.S, Common e J ∧
    ∃ z : ℕ → Values Plane (Hilbert U.P.L.μ),
      (∀ j, Plain e (J j) (U.P.change.original O) (z j)) ∧ ∀ j, U.P.q (z j) = O.q := by
  obtain ⟨J,c,h⟩ := U.P.modified
  obtain ⟨z,hz,_⟩ := U.P.primitives c
  exact ⟨J,c,z,hz,fun j => h j _ (hz j)⟩

theorem limit (U : Sample (1/6)) :
    Tendsto (fun n => (U.q n).toContinuousLinearMap) atTop
      (𝓝 (Threshold.Contact.shear ((-U.c) • π₁)).toContinuousLinearMap) := by
  apply Threshold.Contact.assemble_shear
  · have hy : Tendsto (fun j => U.q j Y) atTop (𝓝 0) := by simp [U.qY]
    simpa [π₁] using! U.endpoint.prodMk_nhds hy
  simp [U.qZ]

theorem different : Threshold.Contact.Different U.P.L.S U.P.family.θ := by
  rcases U.times.hi.eq_or_lt with rfl|h
  · obtain ⟨J,c,z,hz,h⟩ := U.alternative
    apply Threshold.Contact.of_two_limits U.P.L.common U.plain X c hz
      (show -U.c ≠ 0 from neg_ne_zero.mpr U.positive.ne') U.endpoint
    change Tendsto (fun j => U.P.q (z j) X) atTop (𝓝 0)
    simp only [h]
    exact tendsto_const_nhds
  exact Threshold.Contact.of_divergence U.P.L.common U.plain X (U.no_limit h)

theorem least : U.P.family.F.Least e U.P.L.S ⊤ :=
  Threshold.Contact.least U.P.marked U.different

theorem strict (ha : 0 < a) : Threshold.Contact.Strict U.P.family.F U.P.family.θ :=
  U.times.gain ha

theorem stable_zero (ha : 0 < a) {D : Type*} [AddCommGroup D] [Module ℝ D] :
    let _ := ExpChart.lieRing C.smooth
    let _ := ExpChart.lieAlgebra C.smooth
    ∀ (A : Piece ⊤ (Mark.second (⊤ : LieIdeal ℝ V)) D)
      (b : FirstMap e (avg U.P.family.θ) (⊤ : LieIdeal ℝ V)),
      residual U.P.L.S U.P.family.θ A C b ⊤ = ⊥ ∧
      stable (residual U.P.L.S U.P.family.θ A C b) = ⊥ :=
  Threshold.Contact.stable_zero U.P.marked (U.strict ha)

end Sample

theorem divergent : Nonempty (Sample 0) := sample le_rfl (by norm_num)
theorem convergent : Nonempty (Sample (1/6)) := sample (by norm_num) le_rfl

end QINilpotent.PaperI.Examples.Strips
