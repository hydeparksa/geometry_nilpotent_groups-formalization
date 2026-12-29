module

public import QINilpotent.PaperI.ExteriorWindow.Signal
public import QINilpotent.PaperI.AreaWindow.Alternatives

/-! A window gives a derivative test on any larger list with the same
physical letter and weight. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Exterior
open Cuts Mark Scaling Areas Transfer Geometry
open scoped RealInnerProductSpace
universe u
variable {Ω L : Type u} {G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [IsProbabilityMeasure μ]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {α : L →ₗ[ℝ] Hilbert μ} {c : ℕ} (C : CentralFiltration e c)
variable (h : Signal e S α)
namespace Signal
variable {H W : Type*} [Group H] [MetricSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {d : ExpChart H W} {σ : DyadicLaw H} {π : H →* G} (hπ : Continuous π)
    {Q : W} {Y : L} {a : ℝ} (y : Corresponds d σ π e Q Y a)
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : E →ₗ[ℝ] W} {δ : Dilations H} {c' : ℕ} (T : Stratified d δ l c')
    [Fintype ι] (v : Basis ι ℝ E) {X : ι → L} {w : ι → ℝ}
    (list : Letters σ d (fun j => l (v j)) w)
    (phys : ∀ j, ∀ t : ℝ, π (d.exp (t • l (v j))) = e.exp (t • X j))
    [MeasurableSpace H] [BorelSpace H] {ν : Measure H} [IsHaarMeasure ν]
    [ν.IsMulRightInvariant] [ν.IsInvInvariant] [MeasurableSpace W] [BorelSpace W]
    (hν : IsAddHaarMeasure (ν.map d.exp.symm))

include C h hπ hν T y

omit [Fintype ι] in
theorem derivative [SFinite ν] {D₀ ρ : ℝ} (t : Shrinks σ d D₀ ρ)
    (ha : 0 < a) {p q : ℕ → Hilbert μ} (window : ReturnWindow e S Y a 1 (α Y) p q) :
    High (Square μ) (ν.map d.exp.symm) (D (stratifiedLaw T) Q
      (atHeight 1 (sampled d ν σ (Scalar.integral e S α ∘ π) (h.cont.comp hπ)))) := by
  let I : Letter d σ (Transfer.pull S π) Q a :=
    ⟨pullSpatial h.P π,pullStrong h.strong hπ,ha.le,y.eig⟩
  have move : ReturnWindow d (Transfer.pull S π) Q a 1 (α Y) p q := by
    refine ⟨window.velocity,fun n => ?_,window.primitive,window.residual⟩
    change HasDerivAt (fun r : ℝ => S.T (π (d.exp (r • Q))) (p n)) (q n) 0
    simp only [y.phys]
    exact window.derivative n
  let _ := hν
  have end' := ((I.split (ν := ν) (stratifiedLaw T) (h.cont.comp hπ)
    (scalar_on_list y.phys C h.strong h.closed) move).tested I.spatial t).high
  rw [normalised_pair σ 1 (h.cont.comp hπ)] at end'
  exact end'

end Signal

end Exterior

end QINilpotent.PaperI
