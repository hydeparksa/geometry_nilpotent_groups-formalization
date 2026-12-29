module

public import QINilpotent.PaperII.AuditOnto.Degree
public import QINilpotent.PaperII.AuditMetric.Comparison

/-! No inverse or surjectivity is required in the two-sided Lipschitz bounds for the horizontal distance. -/
@[expose] public section
namespace QINilpotent.PaperII.Audit
open Module MeasureTheory Measure Filter Topology Set Metric NNReal Weak
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
    (H : Stratified e D i c) [IsIsometricSMul G G]
    {K J : ℝ≥0} {F : G → G} {x : G} {A : G →* G}

include H

theorem onto (hf : LipschitzWith K F) (a : AntilipschitzWith J F) :
    Function.Surjective F := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  have : LocallyCompactSpace G := e.exp.symm.isClosedEmbedding.locallyCompactSpace
  have : SecondCountableTopology G := e.exp.symm.secondCountableTopology
  exact onto_of_haar H haar hf a

theorem bounds (h : bilipschitz e i F) : ∃ K J : ℝ≥0, LipschitzWith K F ∧
    AntilipschitzWith J F := by
  obtain ⟨K,k⟩ := (lip_iff H F).mp h.1
  obtain ⟨C,c,d⟩ := comparison H
  obtain ⟨A,p,b⟩ := h.2
  refine ⟨K,⟨C*(A*C),by positivity⟩,k,AntilipschitzWith.of_le_mul_dist fun x y => ?_⟩
  change dist x y ≤ C*(A*C) * dist (F x) (F y)
  rw [mul_assoc,mul_assoc]
  exact (d _ _).1.trans (mul_le_mul_of_nonneg_left
    ((b x y).trans (mul_le_mul_of_nonneg_left (d _ _).2 p.le)) c.le)

theorem equivalence (h : bilipschitz e i F) :
    ∃ (B : G ≃ G) (K J : ℝ≥0), ⇑B = F ∧ LipschitzWith K B ∧ LipschitzWith J B.symm := by
  obtain ⟨K,J,k,j⟩ := bounds H h
  let B := Equiv.ofBijective F ⟨j.injective,onto H k j⟩
  refine ⟨B,K,J,rfl,k,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  have d : AntilipschitzWith J B := j
  simpa only [B.apply_symm_apply] using d.le_mul_dist (B.symm x) (B.symm y)

theorem bilipschitz_of_inverse {B : G ≃ G} (h : LipschitzWith K B) (k : LipschitzWith J B.symm) :
    bilipschitz e i B := by
  obtain ⟨A,d,m⟩ := (lip_iff H B.symm).mpr ⟨J,k⟩
  refine ⟨(lip_iff H B).mpr ⟨K,h⟩,A,d,fun x y => ?_⟩
  simpa only [B.symm_apply_apply] using m (B x) (B y)

end QINilpotent.PaperII.Audit
