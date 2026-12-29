module

public import QINilpotent.PaperI.SecondMotion.Read

/-! A smaller physical power for a scalar row on one of the two flows. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G U : Type*} [Group G] [AddCommGroup U] [Module ℝ U]
    {S : Action G (Hilbert μ)} {T : Spatial S} {D : Subgroup G} {B : U →ₗ[ℝ] Dual ℝ U}
namespace Motion
variable (m : Motion T D B) {g j k : ℝ → G}
    (hg : ∀ r, g r ∈ D) (hj : ∀ r, j r ∈ D) (hk : ∀ r, k r ∈ D)
variable (w : TwoScales B)
variable {m w} {L : Type*} [TopologicalSpace G] [NormedAddCommGroup L]
    [NormedSpace ℝ L] {e : ExpChart G L} {X Y : L} {a b : ℝ}

theorem Letter.gain [FiniteDimensional ℝ U] [Group.IsNilpotent G]
    (ha : 0 < a) (he : w.height = a+b)
    (u : m.Letter w (fun r : ℝ => e.exp (r^a • Y))) (v : m.Letter w j)
    (z : U) (hv : ∀ r : ℝ, m.a (j r) = r^b • z)
    (lim : Little (moments (fun t : ℝ => m.row (B.flip z) (e.exp (t • Y))))) :
    Below 1 (moments (fun t : ℝ => m.row (B.flip z) (e.exp (t • Y)))) := by
  apply gain_of_doubling (b := b) ha (fun _ => m.row_all _ _) lim
  have hh := u.double v
  rw [he] at hh
  refine hh.mono fun r _ p _ _ => ?_
  simp only [moments]
  rw [m.read u.control.mem r _ z (hv r),two_mul,e.line]

end Motion

end QINilpotent.PaperI.Scaling
