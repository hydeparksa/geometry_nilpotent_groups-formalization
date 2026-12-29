module

public import QINilpotent.PaperI.ExampleStrips.Standard

/-! On the modified cuts each strip contributes either its full area or zero, hence the second marking is exactly the original central coordinate. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Strips
open Module Set Filter Topology
open Heis Contact Paths MeasureTheory Cuts Mark Real
open Threshold.Strips (Law)
open scoped RealInnerProductSpace ENNReal NNReal

namespace Pattern
variable (P : Pattern)

theorem off (i k : ℕ) {f g : Plane → ℝ} (h : i ≠ k) (hf : Strip f) (hg : Strip g) :
    ⟪P.packet i f,P.packet k g⟫ = 0 := by
  rw [scalar_inner (P.packet_ae _ hf) (P.packet_ae _ hg)]
  have he (ω : P.L.Ω) : P.read i f ω * P.read k g ω = 0 := by
    by_cases hi : P.L.k ω = i
    · simp [read,hi,h]
    simp [read,hi]
  simp [he]

theorem unprojected (i k : ℕ) :
    ⟪P.profile.displacement i π₁,P.profile.velocity k X π₂⟫ = 0 := by
  by_cases ne : i = k
  · subst k
    exact P.full _
  rw [P.value,P.slope,real_inner_smul_left,P.off i k ne ((P.regular _).row π₁)
    ((direction _ (P.regular _)).row π₂),mul_zero]

theorem modified :
    ∃ C : ℕ → Space P.L.S, Common e C ∧
      ∀ j (z : Values Plane (Hilbert P.L.μ)), Plain e (C j) (P.change.original O) z →
        P.q z = O.q := by
  obtain ⟨C,hC,hb,hp,hy⟩ := P.L.modified ge irr
  refine ⟨C,hC,fun j z h => ?_⟩
  have hh : P.T.Covered (C j) := hb j
  have hx : P.q z X = 0 := by
    apply tendsto_nhds_unique (P.finite hh h X rfl)
    have he (i k : ℕ) : ⟪(C j).P (P.profile.displacement i π₁),P.profile.velocity k X π₂⟫ = 0 := by
      rw [hp j i _ _ _ (P.periodic i π₁) (P.diff k X π₂),P.unprojected,ite_self]
    simp [he]
  have hv := P.on_Y hh h (hy j)
  apply LinearMap.ext
  intro v
  rw [Threshold.Contact.on_generators,hx,hv,P.on_Z]
  change _ = v.2
  ring

end Pattern

end QINilpotent.PaperI.Examples.Strips
