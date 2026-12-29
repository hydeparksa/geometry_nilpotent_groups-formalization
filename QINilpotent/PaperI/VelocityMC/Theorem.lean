module

public import QINilpotent.PaperI.VelocityMC.Equation

/-! Every stationary logarithmic velocity in all finite moments satisfies the weak structure equation. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

universe u
variable {Ω L : Type u} {G H M : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {θ : L →ₗ[ℝ] Values M (Hilbert μ)}
variable [IsTopologicalGroup H] {m : ℕ} (D : CentralFiltration d m)
variable [IsProbabilityMeasure μ]
namespace Cocycle
variable {F : Cocycle μ G d} (v : F.Velocity e θ)
variable (r : F.Acts S) (strong : S.Strong)
variable [IsTopologicalGroup G] [FiniteDimensional ℝ L] (law : smoothLaw e)

include v r strong law

theorem Velocity.mc :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    MC e S θ := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  intro _ _ a b
  obtain ⟨Q⟩ := split_exists D
  have hm := (v.variation Q r strong law a b).velocity
  obtain ⟨p,hp,_⟩ := realise (fun ω => d.ad (rep (θ a) ω) (rep (θ b) ω))
    (fun l => hm.linear l 2 (by simp))
  exact ⟨p,hp,fun l u hu => v.equation Q r strong law hu l a b (hp l)⟩

end Cocycle

end QINilpotent.PaperI.Scaling
