module

public import QINilpotent.PaperI.OrderedPhysical.Hypotheses
public import QINilpotent.PaperI.OrderedDiagonal.Section

/-! The powers for the visible coordinates at the beginning of §14.
The third entry is stated at every exponent above the infimum. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Ordered
open Cuts Mark Scaling Areas Transfer Powers Traces Transport Geometry
open scoped ENNReal
variable {U ι : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
    [Fintype ι] [DecidableEq ι] (D : Diagonal T ι)
    {G : Type*} [Group G] [TopologicalSpace G]
    {J JS JC : Subgroup G} {w : Dual ℝ U → G → ℝ≥0∞ → ℝ}

structure HiddenPowers (D : Diagonal T ι) (J JS JC : Subgroup G)
    (w : Dual ℝ U → G → ℝ≥0∞ → ℝ) : Prop where
  regular : ∃ t : ℝ, 0 ≤ t ∧ t < 1/2 ∧ ∀ i, PowerOn J (w (D.x i)) t
  passive : ∃ s : ℝ, 0 ≤ s ∧ s < 1/3 ∧ ∀ i, PowerOn JS (w (D.x i)) s
  measured : ∀ i, ∀ b : ℝ, 2/3 < b → PowerOn JS (w (D.p i)) b
  hidden : ∀ i, PowerOn JC (w (D.x i)) (1/4) ∧ PowerOn JC (w (D.p i)) (1/2)

theorem Diagonal.x_annihilates (i : ι) : D.x i ∈ T.first.dualAnnihilator :=
  (Submodule.mem_dualAnnihilator _).mpr (fun v hv => (D.first v).mp hv i)

theorem Diagonal.p_annihilates (i : ι) : D.p i ∈ T.common.dualAnnihilator :=
  (Submodule.mem_dualAnnihilator _).mpr (fun v hv => ((D.common v).mp hv).2 i)

theorem Rates.visible (rates : Rates T J JS w) (rad : radical T = T.first)
    (hidden : ∀ i, PowerOn JC (w (D.x i)) (1/4) ∧ PowerOn JC (w (D.p i)) (1/2)) :
    HiddenPowers D J JS JC w := by
  obtain ⟨t,t₀,t₁,reg⟩ := rates.regular
  obtain ⟨s,s₀,s₁,pas⟩ := rates.passive
  rw [rad] at reg pas
  exact ⟨⟨t,t₀,t₁,fun i => reg _ (D.x_annihilates i)⟩,
    ⟨s,s₀,s₁,fun i => pas _ (D.x_annihilates i)⟩,
    fun i => rates.measured _ (D.p_annihilates i),hidden⟩

end Ordered

end QINilpotent.PaperI
