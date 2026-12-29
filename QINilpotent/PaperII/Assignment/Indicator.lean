module

public import QINilpotent.PaperII.Assignment.Flow
public import QINilpotent.PaperII.Assignment.Lines
public import QINilpotent.PaperII.Forms.Target
public import QINilpotent.PaperII.Volume.Haar

/-! If a divergence-free field is pointwise parallel to a fixed horizontal
direction, that direction preserves the event where the field is non-zero. -/
@[expose] public section
namespace QINilpotent.PaperII.Assignment
open Module Filter Topology Set Metric MeasureTheory Measure NNReal
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c) [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
    {E R : Submodule ℝ V}
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [LocallyCompactSpace G] [SecondCountableTopology G]
    {S : G → Prop} {B : G ≃ G} {K J : ℝ≥0}

open Weak Forms

omit [FiniteDimensional ℝ V] in
theorem scalar_flow {v : V} {u : G → ℝ} (hu : LocalField μ u)
    (hz : annihilates μ e (i v) u) (hs : ∀ᵐ y ∂μ, u y ≠ 0 ↔ S y) :
    ∀ᵐ y ∂μ, ∀ᵐ t : ℝ, S y → S (y * H.horizontal.lift (t • v)) := by
  let : MeasurableSpace L := borel L
  have : BorelSpace L := ⟨rfl⟩
  have := haar_right e D μ H.smooth
  have ml : Measurable (fun t : ℝ => e.exp (t • i v)) :=
    (e.exp.continuous.comp (continuous_id.smul continuous_const)).measurable
  filter_upwards [hz.flow_eq H.smooth hu,hs,parallel_ae ml hs] with y he h h'
  filter_upwards [he,h'] with t ht ht'
  change S y → S (y * e.exp (i (t • v)))
  rw [map_smul]
  exact fun hy => ht'.mp (ht.symm ▸ h.mpr hy)

theorem indicator_flow {v : V} (hv : v ≠ 0) {W : G → V}
    (hw : LocalField μ W) (hd : divFree μ e i W)
    (hs : ∀ᵐ y ∂μ, ∃ r : ℝ, W y = r • v ∧ (r ≠ 0 ↔ S y)) :
    ∀ᵐ y ∂μ, ∀ᵐ t : ℝ, S y → S (y * H.horizontal.lift (t • v)) := by
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_ne_zero ℝ hv
  refine scalar_flow H (hw.postcomp f.toContinuousLinearMap.continuous) ?_ ?_
  · intro φ
    refine Eq.trans ?_ ((integral_mul_const (f v)
      (fun y => gradient e φ.val y (i (W y))) (μ := μ)).trans (by rw [hd φ,zero_mul]))
    apply integral_congr_ae
    filter_upwards [hs] with y hy
    obtain ⟨r,hr,_⟩ := hy
    change gradient e φ.val y (i v) * f (W y) = _
    rw [hr,map_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_left_comm,mul_assoc]
  · filter_upwards [hs] with y hy
    obtain ⟨r,hr,h⟩ := hy
    change f (W y) ≠ 0 ↔ S y
    simpa [hr,hf] using h

theorem indicator_invariant
    (hs : ∀ v ∈ E, v ≠ 0 → ∃ W, LocalField μ W ∧ divFree μ e i W ∧
      ∀ᵐ y ∂μ, ∃ r : ℝ, W y = r • v ∧ (r ≠ 0 ↔ S y)) :
    invariantAlong H.horizontal μ E S := by
  intro v hv
  by_cases h : v = 0
  · subst v
    simp [Horizontal.lift,e.zero]
  obtain ⟨W,l,d,t⟩ := hs v hv h
  exact indicator_flow H h l d t

end QINilpotent.PaperII.Assignment
