module

public import QINilpotent.PaperI.DetectRays.Summation

/-! On an inner ray the ordinary scalar integral is the original reading with a linear marking and two stationary endpoint corrections. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric
open Cuts PaperII.Weak

universe u
variable {Ω L : Type u} {G H M : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {θ : L →ₗ[ℝ] Values M (Hilbert μ)}
variable [IsTopologicalGroup H] {m : ℕ} (D : CentralFiltration d m)
variable [IsProbabilityMeasure μ]
variable {F : Cocycle μ G d} (Q : Split D) (r : F.Acts S) {z : Values M (Hilbert μ)}
    (hz : PolyMoments μ (rep z)) (h : (r.change Q hz.all).Marked e S θ)
    (l : Dual ℝ M) (kill : ∀ x y, l (d.ad x y) = 0)
    {N : Submodule ℝ M} (hN : d.ideal N) (hn : Cocycle.Concentrated N θ)
    {Y : L} (hy : mean μ (θ Y) ∈ N)

include h kill hN hn hy

theorem scalar_chord (ch : ChordSmall μ (fun t ω => l (F.b (e.exp (t • Y)) ω))) :
    ChordSmall μ (fun t => ⇑(Scalar.integral e S ((fluct.comp θ).flip l) (e.exp (t • Y)))) := by
  have kd : derived d N ≤ LinearMap.ker l := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,_,y,_,rfl⟩
    exact kill _ _
  refine ch.correct (hz.linear l) (fun t => F.mp (e.exp (t • Y)))
    (a := l (mean μ (θ Y))) (fun t => ?_)
  have hg : mean μ (θ (e.exp.symm (e.exp (t • Y)))) ∈ N := by
    rw [e.exp.symm_apply_apply,map_smul,map_smul]
    exact N.smul_mem t hy
  refine (h.velocity.inner_ae D h.acts h.strong hN l (fun _ hz => kd hz) hn _ hg).trans ?_
  filter_upwards with ω
  change l (F.adjust (rep z) (e.exp (t • Y)) ω - mean μ (θ (e.exp.symm (e.exp (t • Y))))) = _
  simp only [Cocycle.adjust,changeLog,e.exp.symm_apply_apply,map_sub,map_smul,smul_eq_mul,
    abelian_product D l kill,map_neg]
  ring

end QINilpotent.PaperI.Geometry
