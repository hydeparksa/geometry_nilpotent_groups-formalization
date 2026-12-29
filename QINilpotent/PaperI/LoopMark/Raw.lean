module

public import QINilpotent.PaperI.LoopMark.Congruence
public import QINilpotent.PaperI.LoopQuadratic.Theorem
public import QINilpotent.PaperI.WordRates.Polynomial

/-! Physical first and second rows and uniform control on compact sets. -/
@[expose] public section
namespace QINilpotent.PaperI.Loops
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
variable {Ω G L H M : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    [Group H] [TopologicalSpace H] [NormedAddCommGroup M] [NormedSpace ℝ M]
    {d : ExpChart H M} {U : Type*} [AddCommGroup U] [Module ℝ U]
    (e : ExpChart G L) (F : Cocycle μ G d) (r : L →ₗ[ℝ] M)
    (v : M →ₗ[ℝ] U) (s : U →ₗ[ℝ] M) (l : Dual ℝ M)

noncomputable def firstRow (g : G) (ω : Ω) : U :=
  v (F.b g ω - r (e.exp.symm g))

noncomputable def fresh (g : G) (ω : Ω) : U :=
  v (r (e.exp.symm g)) + (1/2 : ℝ) • firstRow e F r v g ω

noncomputable def raw (g : G) (ω : Ω) : ℝ :=
  l (comparison d (s.comp v) (r (e.exp.symm g)) (F.b g ω))

variable [IsProbabilityMeasure μ] [FiniteDimensional ℝ L] [FiniteDimensional ℝ M]
    (hc : OnCompacts μ F.b)

theorem compact_mark : OnCompacts μ (fun g _ => r (e.exp.symm g)) := by
  intro B hB p
  have hp := p.continuous_of_finiteDimensional.comp
    (r.continuous_of_finiteDimensional.comp e.exp.symm.continuous)
  obtain ⟨K,hK⟩ := hB.exists_bound_of_continuousOn hp.continuousOn
  refine ⟨fun g _ _ => memLp_const (p (r (e.exp.symm g.val))),_,.const _ (abs_nonneg K),fun g R hR hg q hq ht => ?_⟩
  rw [Real.rpow_zero,mul_one,lp_const (le_trans (by norm_num) hq) (p (r (e.exp.symm g.val)))]
  exact (hK _ g.property).trans (le_abs_self _)

include hc

theorem compact_pair :
    OnCompacts μ (fun g ω => (r (e.exp.symm g), F.b g ω)) :=
  fun B hB => (compact_mark (μ := μ) e r B hB).prod (hc B hB)

theorem compact_first : OnCompacts μ (firstRow e F r v) := by
  let A := v.comp (LinearMap.snd ℝ M M - LinearMap.fst ℝ M M)
  exact (compact_pair e F r hc).linear A

theorem compact_fresh : OnCompacts μ (fresh e F r v) := by
  let A := (v.comp (LinearMap.fst ℝ M M)) +
    (1/2 : ℝ) • v.comp (LinearMap.snd ℝ M M - LinearMap.fst ℝ M M)
  exact (compact_pair e F r hc).linear A

theorem compact_raw [IsTopologicalGroup H] {m : ℕ} {D : CentralFiltration d m} (Q : Split D) :
    OnCompacts μ (raw e F r v s l) :=
  ((compact_pair e F r hc).poly (comparison_poly Q (s.comp v))).linear l

omit hc [IsProbabilityMeasure μ] [FiniteDimensional ℝ L] [FiniteDimensional ℝ M] in
theorem raw_one : raw e F r v s l 1 =ᵐ[μ] 0 := by
  filter_upwards [F.one] with ω ho
  have he : e.exp.symm 1 = 0 := by rw [← e.zero,e.exp.symm_apply_apply]
  have hd : d.exp.symm 1 = 0 := by rw [← d.zero,d.exp.symm_apply_apply]
  simp [raw,Powers.comparison,ExpChart.product,ho,he,hd,d.zero]

end QINilpotent.PaperI.Loops
