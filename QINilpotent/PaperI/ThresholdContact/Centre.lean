module

public import QINilpotent.PaperI.ThresholdContact.Extensions
public import QINilpotent.PaperI.ThresholdContact.Marked
public import QINilpotent.PaperI.StationaryVelocity.Rigidity

/-! The central value is fixed by every linear extension because it is a bracket. Thus the original sequence already converges on the centre. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric


namespace Threshold
namespace Contact
open Cuts Mark Examples.Heis Scaling
open scoped RealInnerProductSpace ENNReal Pointwise

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Cocycle μ H e} {S : Action H (Hilbert μ)}
    {θ : V →ₗ[ℝ] Values V (Hilbert μ)} (h : F.Marked e S θ)
variable (identity : ∀ a : V, O.p (Mark.mean μ (θ a)) = O.p a)
    {P : ℕ → Space S} (common : Common e P)
    {z : ℕ → Values Plane (Hilbert μ)}
    (hz : ∀ j, Plain e (P j) ((initial e S e θ).original O) (z j))

theorem onto : Function.Surjective O.p := fun x => ⟨(x,0),rfl⟩

theorem vertical (v : V) (hv : O.p v = 0) : v ∈ series C 1 := by
  have h : e.ad X Y ∈ series C 1 := (intrinsic C).lower X (p := 0)
    (show Y ∈ series C 0 from Submodule.mem_top)
  rw [XY] at h
  have he : v = v.2 • Z := by
    change v.1 = 0 at hv
    ext <;> simp [hv,Z]
  exact he.symm ▸ (series C 1).smul_mem _ h

include h common

theorem primitives :
    ∃! z : ℕ → Values Plane (Hilbert μ), ∀ j, Plain e (P j) ((initial e S e θ).original O) (z j) :=
  (h.step_two C O common onto C vertical).1

include hz identity

theorem centre : Tendsto (fun j => (initial e S e θ).qseq O z j Z) atTop (𝓝 1) := by
  apply test_extensions.mpr
  intro L hL
  let _ := ExpChart.lieRing C.smooth
  let _ := ExpChart.lieAlgebra C.smooth
  let D := (⊤ : Submodule ℝ (ℕ → ℝ))
  obtain ⟨B,h₁,h₂⟩ := (h.step_two C O common onto C vertical).2 z hz D
    (L.comp D.subtype) le_top (fun x a hx => hL _ a hx) (fun _ _ => Submodule.mem_top)
  have he (v) : (B v).1 = v.1 := (h₁ v).trans (identity v)
  have br : B (e.ad X Y) = e.ad (B X) (B Y) := B.map_lie X Y
  rw [XY,Examples.Heis.bracket,he,he,show area X.1 Y.1 = 1 by simp [X,Y,area],one_smul] at br
  have eq := h₂ Z LinearMap.id
  rw [br] at eq
  exact eq.symm

end Contact

end Threshold

end QINilpotent.PaperI
