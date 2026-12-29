module

public import QINilpotent.PaperI.GaugeVelocity.Rebase

/-! Changing the logarithmic cocycle by a stationary field. -/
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
variable [IsTopologicalGroup H] {m : ℕ} {D : CentralFiltration d m} (Q : Split D)
variable [IsProbabilityMeasure μ]
namespace Cocycle
variable {F : Cocycle μ G d} (r : F.Acts S)
variable {b : Values M (Hilbert μ)} (hb : HasMoments μ (rep b))

include r

omit [IsProbabilityMeasure μ] [IsTopologicalGroup H] [TopologicalSpace G] in
theorem Acts.change_rule (b : Values M (Hilbert μ)) (g k : G) :
    (fun ω => changeLog d (rep b ω,F.b (g*k) ω,rep b (F.shift (g*k) ω))) =ᵐ[μ]
      fun ω => d.product (changeLog d (rep b ω,F.b g ω,rep b (F.shift g ω)),
        changeLog d (rep b (F.shift g ω),F.b k (F.shift g ω),rep b (F.shift k (F.shift g ω)))) := by
  filter_upwards [F.rule g k,r.rebase b g k] with ω e f
  apply d.exp.injective
  simp only [e,f,change_exp,ExpChart.product,d.exp.apply_symm_apply]
  group

noncomputable def Acts.change (Q : Split D) (r : F.Acts S) (hb : HasMoments μ (rep b)) :
    Cocycle μ G d where
  b g ω := changeLog d (rep b ω,F.b g ω,rep b (F.shift g ω))
  shift := F.shift
  mp := F.mp
  moments g := (hb.pair ((F.moments g).pair (hb.shift (F.mp g)))).poly (change_poly Q)
  rule := r.change_rule b

omit [TopologicalSpace G]

theorem Acts.change_acts : (r.change Q hb).Acts S := r

theorem Acts.change_map (g : G) (ω : Ω) :
    (r.change Q hb).map ω g =
      (d.exp (rep b ω))⁻¹ * F.map ω g * d.exp (rep b (F.shift g ω)) :=
  change_exp _ _ _

end Cocycle

end QINilpotent.PaperI.Scaling
