module

public import QINilpotent.PaperI.AuditHull.Ergodic
public import QINilpotent.PaperI.HullClosure.Jets

/-! Paper I §2. Starting with an arbitrary quasi-isometry, produce a smooth representative at bounded distance and a regular ergodic hull. The samples range over the compact closure of its rebased maps, with all left-frame derivatives uniformly bounded. -/
@[expose] public section
namespace QINilpotent.PaperI.Hull
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Metric Geometry
universe u
variable {G H : Type*} [Group G] [MetricSpace G] [IsIsometricSMul G G] [Group H] [MetricSpace H] [IsIsometricSMul H H]
    {L : Type u} {M : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    {e : ExpChart G L} {d : ExpChart H M}
variable [IsTopologicalGroup G] [IsTopologicalGroup H]
variable [FiniteDimensional ℝ M] {c m : ℕ} (C : CentralFiltration e c) (D : CentralFiltration d m)
variable (u : Subdivision G) (v : Subdivision H) {A E : ℝ} {f : G → H}



omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ M] [IsTopologicalGroup G] [IsTopologicalGroup H]
    [IsIsometricSMul G G] [IsIsometricSMul H H] in
theorem smooth_of_rebased (law : smoothLaw d) (h : SmoothSample e d (rebased f 1)) :
    SmoothSample e d f := by
  have t := ContDiff.comp (g := d.product) law (ContDiff.prodMk
    (contDiff_const (c := d.exp.symm (f 1))) h)
  simpa only [SmoothSample,Function.comp_def,ExpChart.product,d.exp.apply_symm_apply,rebased,
    one_mul,mul_inv_cancel_left] using t

include C D u v in
theorem regular_ergodic_hull (h : QuasiIsometry A E f) :
    ∃ (s : G → H) (J : ℝ), SmoothSample e d s ∧ (∀ x, dist (f x) (s x) ≤ J) ∧
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (T : RegularHull μ e d), range T.map = closure (range (rebased s)) ∧
      IsCompact (range T.map) ∧ Family.SmoothLimits e d (range T.map) ∧
      (∀ ω, SmoothSample e d (T.map ω)) ∧ UniformFrames e d T.map ∧
      ∀ ω x, frame e d (T.map ω) 0 0 x = T.jet (T.shift.act x ω) := by
  have : LocallyCompactSpace G := e.exp.symm.isClosedEmbedding.locallyCompactSpace
  have : LocallyCompactSpace H := d.exp.symm.isClosedEmbedding.locallyCompactSpace
  obtain ⟨K,hK⟩ := exists_nat_gt (A + E + A*E)
  let g (x) := (f 1)⁻¹ * f x
  have a : WordQI (unitBall G) (unitBall H) K g :=
    (based_metric h (f 1)⁻¹).words (by simp) u v hK
  obtain ⟨F,J,U,hU,hF⟩ := regular_family C.smooth D.smooth (u.compact 1)
    (unit_nhds G) (v.compact 1) (unit_nhds H) (fun _ : Unit => g) (fun _ => a)
  let s (x : G) := f 1 * U () x
  have r : range (rebased s) = {b | ∃ i x, b = rebased (U i) x} := by
    have q : rebased s = rebased (U ()) := by
      ext x y
      simp only [s,rebased,mul_inv_rev, mul_assoc,inv_mul_cancel_left]
    rw [q]
    exact Set.ext fun b => ⟨fun ⟨x,e⟩ => ⟨(),x,e.symm⟩,fun ⟨_,x,e⟩ => ⟨x,e.symm⟩⟩
  rw [← r] at hF
  have m : rebased s 1 ∈ F.carrier := hF.symm ▸ subset_closure (mem_range_self 1)
  have smooth := smooth_of_rebased D.smooth
    (Atlas.Fits.smooth_sample F.law F.out (F.fits _ m))
  obtain ⟨Ω,mΩ,μ,hμ,T,t,p,b,k⟩ := F.full_hull u v C ⟨_,m⟩
  refine ⟨s,J,smooth,?_,Ω,mΩ,μ,hμ,T,t.trans hF,t.symm ▸ F.compact,
    t.symm ▸ F.smooth_limits,p,b,k⟩
  intro x
  have eq := unit_dist (hU () x).1
  rw [show s x = f 1 * U () x from rfl,← dist_mul_left (f 1)⁻¹,inv_mul_cancel_left]
  exact eq

end QINilpotent.PaperI.Hull
