module

public import QINilpotent.PaperI.AuditMoving.Existence
public import QINilpotent.PaperI.AuditHull.Theorem

/-! The compact regular family at moving basepoints consists of the closure of the translates of a uniformly close smooth approximation. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

open PaperII Scaling Geometry Metric
open scoped NNReal

open Hull

universe u w
variable {G H : Type*} [Group G] [MetricSpace G] [IsIsometricSMul G G]
    [Group H] [MetricSpace H] [IsIsometricSMul H H]
    {L : Type u} {M : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {e : ExpChart G L} {d : ExpChart H M}
    [IsTopologicalGroup G] [IsTopologicalGroup H]
    {c m : ℕ} {C : CentralFiltration e c} {D : CentralFiltration d m}
    {P : Split C} {Q : Split D} (Φ : Identification P Q)
    (u : Subdivision G) (v : Subdivision H) {A E : ℝ} {F : ℕ → G → H}

include u v

theorem smooth_origins {R : ℕ → ℝ} (hr : Tendsto R atTop atTop)
    (qi : ∀ n, QuasiIsometry A E (F n)) (lim : PointwiseLimit Φ R F) :
    ∃ (T : Family e d (unitBall G) (unitBall H)) (U : ℕ → G → H) (J : ℝ),
      (∀ n x, dist (F n x) (U n x) ≤ J) ∧ (∀ n, SmoothSample e d (U n)) ∧
      (∀ n, rebased (U n) 1 ∈ T.carrier) ∧
      ConeLimit Φ R (fun n => rebased (U n) 1) ∧
      T.carrier = closure {f | ∃ n g, f = rebased (U n) g} ∧
      UniformFrames e d (fun f : T.carrier => f.val) ∧
      ∃ (K D : ℝ), ∀ f ∈ T.carrier, QuasiIsometry K D f := by
  have : LocallyCompactSpace G := e.exp.symm.isClosedEmbedding.locallyCompactSpace
  have : LocallyCompactSpace H := d.exp.symm.isClosedEmbedding.locallyCompactSpace
  obtain ⟨K,hK⟩ := exists_nat_gt (A+E+A*E)
  let g (n : ℕ) (x : G) := (F n 1)⁻¹ * F n x
  have h (n : ℕ) : WordQI (unitBall G) (unitBall H) K (g n) :=
    (based_metric (qi n) (F n 1)⁻¹).words (by simp) u v hK
  obtain ⟨a,_,_,cmp⟩ := comparison P Q (u.compact 1) (unit_nhds G) (v.compact 1) (unit_nhds H) K
  have hc := (lim.based hr).cone hr (A := a) (fun n => (cmp _ (h n)).upper)
  obtain ⟨T,J,U,hu,hT⟩ := regular_family C.smooth D.smooth (u.compact 1)
    (unit_nhds G) (v.compact 1) (unit_nhds H) g h
  let V (n : ℕ) (x : G) := F n 1 * U n x
  have eq (n) : rebased (V n) = rebased (U n) := by
    ext x y
    simp only [V,rebased,mul_inv_rev, mul_assoc,inv_mul_cancel_left]
  have mem (n) : rebased (V n) 1 ∈ T.carrier := by
    rw [eq,hT]
    exact subset_closure ⟨n,1,rfl⟩
  refine ⟨T,V,J,?_,fun n => smooth_of_rebased D.smooth
    (Atlas.Fits.smooth_sample T.law T.out (T.fits _ (mem n))),mem,?_,?_,
    T.atlas.uniform_frames T.law T.out _ (fun f => T.fits _ f.property),
    _,_,fun f hf => metric_of_word u v (T.qi f hf)⟩
  · intro n x
    rw [show V n x = F n 1 * U n x from rfl,← dist_mul_left (F n 1)⁻¹,inv_mul_cancel_left]
    exact unit_dist (hu n x).1
  · simp_rw [eq]
    exact hc.replace hr (fun n => (h n).based) (Window.compact_power (v.compact 1) J) hu
  simp_rw [eq]
  exact hT

end QINilpotent.PaperI.Moving
