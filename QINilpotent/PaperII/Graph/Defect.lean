module

public import QINilpotent.PaperII.Graph.Pair

/-! Subtract the three weak equations for the two directions
and their sum. The derivative in the common commuting direction of
the failure of additivity vanishes. -/
@[expose] public section
namespace QINilpotent.PaperII.Graph
open Module Filter Topology Set Metric MeasureTheory NNReal Weak Forms Assignment QINilpotent.PaperII.Relation Leaf
open MeasureTheory.Measure (IsAddHaarMeasure IsHaarMeasure IsMulRightInvariant)
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
    {v w u : V} {J : V →L[ℝ] V} {x : G} {ξ η : V →L[ℝ] ℝ}
    {B : G ≃ G} {k l : ℝ≥0} {A : V →ₗ[ℝ] V}
    [LocallyCompactSpace G] [IsIsometricSMul G G] [MeasurableSpace G] [BorelSpace G]
    {μ : Measure G} [IsHaarMeasure μ] [SecondCountableTopology G]
    {ι : Type*} [Finite ι] {R : ι → Submodule ℝ V} {j d a b : ι}

noncomputable def defect (H : Stratified e D i c) (B : G ≃ G) (J : V →L[ℝ] V)
    (Φ : Submodule ℝ V → ℝ) (η : V →L[ℝ] ℝ) (v w : V) (x : G) :=
  reading H B J Φ η (v+w) x - reading H B J Φ η v x - reading H B J Φ η w x

omit [IsTopologicalGroup G] [Group G] [LocallyCompactSpace G] [IsIsometricSMul G G]
    [BorelSpace G] [IsHaarMeasure μ] [SecondCountableTopology G] in
theorem sub_local {a b : G → ℝ} (p : LocalField μ a) (q : LocalField μ b) :
    LocalField μ (fun x => a x - b x) := (p.pair q).postcomp (continuous_fst.sub continuous_snd)

variable [MeasurableSpace V] [BorelSpace V] {Φ : Submodule ℝ V → ℝ}

theorem defect_local (H : Stratified e D i c) (hf : LipschitzWith k B) (J : V →L[ℝ] V)
    (h : Weight 1 Φ) (η : V →L[ℝ] ℝ) (v w : V) : LocalField μ (defect H B J Φ η v w) :=
  sub_local (sub_local (reading_local H hf J h η _) (reading_local H hf J h η _))
    (reading_local H hf J h η _)

omit [Finite ι] in
theorem defect_derivative (r : Decomposition H.horizontal R)
    (hf : LipschitzWith k B) (hi : LipschitzWith l B.symm) (q : Projection R d J)
    (hv : v ∈ R a) (hw : w ∈ R a) (hu : u ∈ R b) (ne : a ≠ b)
    (f : e.ad (i v) (i u) = 0) (g : e.ad (i w) (i u) = 0)
    (h : Weight 1 Φ) (η : V →L[ℝ] ℝ) :
    annihilates μ e (i u) (defect H B J Φ η v w) := by
  intro φ
  let U := reading H B J Φ η
  have eq (z : V) (hz : z ∈ R a) (p : e.ad (i z) (i u) = 0) :
      (∫ x, field e (i u) φ.val x * U z x ∂μ) = ∫ x, field e (i z) φ.val x * U u x ∂μ := by
    simpa only [pair_apply,zero_smul,one_smul,zero_add,add_zero] using
      (pair_flat H.smooth p).equation (μ := μ) (q.thin r hz hu ne) hf hi h η (0,1) (1,0) φ
  have s : e.ad (i (v+w)) (i u) = 0 := by simp [f,g]
  have int (v w : V) := field_int H.smooth (μ := μ) (reading_local H hf J h η v) φ (i w)
  change (∫ x, field e (i u) φ.val x * (U (v+w) x - U v x - U w x) ∂μ) = 0
  simp_rw [mul_sub]
  erw [integral_sub ((int (v+w) u).sub (int v u)) (int w u),integral_sub (int (v+w) u) (int v u),
    eq _ ((R a).add_mem hv hw) s,eq _ hv f,eq _ hw g]
  simp only [field,map_add,add_mul]
  erw [integral_add (int u v) (int u w)]
  simp only [U,field]
  ring

end QINilpotent.PaperII.Graph
