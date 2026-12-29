module

public import QINilpotent.PaperII.Horizon.Transfer

/-! The limit on one translate is also a limit of the first
projections on all the other translates. The comparison only uses
that the bases become indistinguishable after rescaling. -/
@[expose] public section
namespace QINilpotent.PaperII.Horizon
open Module Filter Topology Set Metric NNReal Forms MeasureTheory Leaf
open MeasureTheory.Measure (IsAddHaarMeasure)
open scoped RealInnerProductSpace InnerProduct ContDiff
open MeasureTheory.Measure (IsHaarMeasure)
open Graph WeakMinor

variable {G E : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {D : Dilations G}
    {f g : E → G} {k l : ℝ≥0} {x y : G} {r : ℝ}
variable {L V : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {c : ℕ}
    {P : Horizontal e D V} {d : ℕ} [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [IsAddHaarMeasure ν]
    {α : Form V d}
variable [IsTopologicalGroup G] [LocallyCompactSpace G] [IsIsometricSMul G G]
    [FiniteDimensional ℝ L] {H : Stratified e D i c} {B : G ≃ G} {T : E →L[ℝ] V}
variable {u : G → V}

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ L] [IsIsometricSMul G G] in
theorem close (H : Stratified e D i c) (a : LipschitzWith k u)
    (x y : G) (v : V) :
    Tendsto (fun n => scale n • (u (x * e.exp (i ((scale n)⁻¹ • v))) -
      u (y * e.exp (i ((scale n)⁻¹ • v))))) filter (𝓝 0) := by
  let z (r : ℝ) := e.exp (i (r⁻¹ • v))
  have b : ∀ᶠ r in 𝓝[>] (0:ℝ), D.δ r (z r) ∈ closedBall 1 (dist (e.exp (i v)) 1) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    unfold z
    rw [H.scale hr,smul_inv_smul₀ (ne_of_gt hr)]
    exact mem_closedBall.mpr le_rfl
  have t := ((RowLeaves.close D b x y).comp shrink).const_mul (k : ℝ)
  rw [mul_zero] at t
  rw [tendsto_iff_dist_tendsto_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t
    (.of_forall fun _ => dist_nonneg)
  filter_upwards with n
  rw [dist_zero_right,norm_smul,Real.norm_of_nonneg (pos n).le,← dist_eq_norm,
    Function.comp_apply,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (a.dist_le_mul _ _) (pos n).le

noncomputable def first (H : Stratified e D i c) (B : G ≃ G) (T : E →L[ℝ] V) (x : G) :=
  H.horizontal.p ∘ B ∘ sheet e i T x

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem common (H : Stratified e D i c) (a : LipschitzWith k B)
    (p : Limit D (B ∘ sheet e i T x) f) (y : G) (z : E) :
    Tendsto (fun n => H.horizontal.p (blow D (B ∘ sheet e i T y) n z)) filter
      (𝓝 (H.horizontal.p (f z))) := by
  let u := H.horizontal.p ∘ B
  obtain ⟨_,l⟩ := H.horizontal.proj_lip
  have w := close H (l.comp a) y x (T z)
  have s := (tendsto_nhdsWithin_iff.mp shrink).1.smul_const (u x - u y)
  have d := (w.add s).add ((H.horizontal.cont.tendsto _).comp (p z))
  rw [zero_smul,zero_add,zero_add] at d
  apply d.congr'
  filter_upwards with n
  simp only [Function.comp_apply,project,sheet,map_zero,e.zero,mul_one,map_smul,u]
  rw [← smul_add,← smul_add]
  congr 1
  abel

end QINilpotent.PaperII.Horizon
