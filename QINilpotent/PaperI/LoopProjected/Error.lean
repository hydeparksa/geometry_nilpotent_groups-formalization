module

public import QINilpotent.PaperI.LoopProjected.Passive

/-! The spatial error on the difference of the two potentials has the displacement cost. -/
@[expose] public section
namespace QINilpotent.PaperI.Loops
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
variable {Ω G L U : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {w : Bool → L} {P : G →* G} (π : Projection e w P)
    [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ} {S : Action G (Hilbert μ)}
    {A : Coefficients Ω U} {R : Potential S T}
variable {σ : DyadicLaw G} {d : ℝ} {ι : Type*} [Fintype ι] (f : Flag.Frame T ι)
variable [IsProbabilityMeasure μ] [FiniteDimensional ℝ U]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
    [IsHaarMeasure ν] [SFinite ν] [ν.IsInvInvariant] [ν.IsMulRightInvariant]
    [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L]
    {C q : ℝ} (t : Shrinks σ e C q) (law : smoothLaw e)
    (hν : IsAddHaarMeasure (ν.map e.exp.symm))
    {u : ℝ} (B : Comparison π f σ d R)
    (I : Letter e σ S (w true) 1) (h : Equations R e (w true) A)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {r : ℕ} (H : Stratified e δ i r)
variable (hd : d ∈ Icc (0:ℝ) 1) (hu : 1 + d < u) {y : Dual ℝ U}
    {τ : U →ₗ[ℝ] Dual ℝ U} (terms : SplitLinear μ T A y τ)

include hd hu law I h

omit [FiniteDimensional ℝ L] [BorelSpace L] [IsInvInvariant ν] in
theorem passive_density (m : Measured σ R (Coordinates.frame f) (fee f d))
    (hf : Boxes μ σ 1 R.f) :
    Paid e ν σ μ (u-1) (density (Coordinates.frame f) R A) := by
  obtain ⟨z,hz,hz'⟩ := exists_between hu
  have line := spatial_line h I m hf zero_le_one zero_lt_one
    (fun l n p hp => (fee_total f hd.1 l n p hp).trans (show 2*d ≤ z by linarith [hd.2]))
    (fun n => by linarith [fee_le f hd.1 n]) (by linarith [hd.1])
  exact .of_varies (density_varies _ h) (line.strict ν law _ (sub_lt_sub_right hz' 1) _).high

include hν H t B terms
set_option maxHeartbeats 600000 in
theorem relative_error :
    Paid e ν σ μ (u-1) (fun g ω => R.error A g ω - (π.project R).error A g ω) := by
  have nn : 0 ≤ u-1 := by linarith [hd.1]
  have hc := (R.shift_paid t law hν h.fixed nn).sub
    ((π.project R).shift_paid t law hν h.fixed nn)
  have hc' := relative_area π f law hν B I h H hu τ
  let l := τ.flip A.i + y
  have hl := paid_boxes (e := e) (ν := ν) ((R.first.sub (π.project R).first).map l)
    (B.difference.map l) (show d < u-1 by linarith)
  have J : Letter e σ (action S P) (w true) 1 :=
    ⟨(π.project R).P,(π.project R).strong,I.nonneg,I.eigen⟩
  have hD := (passive_density f law I h hd hu B.measured B.full (ν := ν)).sub
    (passive_density f law J (π.space_eq h) hd hu B.restricted B.projected)
  refine paid_congr (((hc.add (hc'.mul (1/2))).add hl).add hD) ?_
  intro g
  filter_upwards [(R.P.mp g).quasiMeasurePreserving.ae (terms.expand (Coordinates.frame f)),
    ((π.project R).P.mp g).quasiMeasurePreserving.ae (terms.expand (Coordinates.frame f))]
    with ω a b
  simp only [Potential.error,density,l,map_sub,LinearMap.add_apply,LinearMap.flip_apply,a,b]
  ring

end QINilpotent.PaperI.Loops
