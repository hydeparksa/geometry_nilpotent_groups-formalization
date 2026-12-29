module

public import QINilpotent.PaperII.Horizon.Limit

/-! Horizontal derivatives rescale without a factor.
Any constant form that vanishes on the original plane
therefore vanishes on the limiting projection as well. -/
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

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem project (P : Horizontal e D V) (f : E → G) (n : ℕ) (u : E) :
    P.p (blow D f n u) = scale n • (P.p (f ((scale n)⁻¹ • u)) - P.p (f 0)) := by
  rw [blow,P.scale (pos _),P.add,P.inv,sub_eq_neg_add]


noncomputable def zoom (r : ℝ) (u : E → V) (x : E) := r⁻¹ • (u (r • x) - u 0)

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem zoom_lip {u : E → V} (b : LipschitzWith k u) (h : 0 < r) :
    LipschitzWith k (zoom r u) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [zoom,zoom,dist_smul₀,dist_sub_right,Real.norm_of_nonneg (by positivity)]
  have t := mul_le_mul_of_nonneg_left (b.dist_le_mul (r • x) (r • y)) (inv_nonneg.mpr h.le)
  rwa [dist_smul₀,Real.norm_of_nonneg h.le,mul_left_comm r⁻¹,← mul_assoc r⁻¹,
    inv_mul_cancel₀ h.ne',one_mul] at t

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem derivative {u : E → V} {z : E} (h : 0 < r)
    (b : DifferentiableAt ℝ u (r • z)) :
    fderiv ℝ (zoom r u) z = fderiv ℝ u (r • z) := by
  let L := r • ContinuousLinearMap.id ℝ E
  have t := ((b.hasFDerivAt.comp z L.hasFDerivAt).sub_const (u 0)).const_smul r⁻¹
  apply t.fderiv.trans
  apply ContinuousLinearMap.ext
  intro v
  simp only [smul_apply,L,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,map_smul,
    inv_smul_smul₀ h.ne']

theorem zoom_limit {u v : E → V} {R : ℕ → ℝ} {U : Filter ℕ} [U.NeBot]
    (a : LipschitzWith k u) (h : ∀ n, 0 < R n)
    (p : ∀ z, Tendsto (fun n => zoom (R n) u z) U (𝓝 (v z))) :
    WeakMinor.null ν u d ≤ WeakMinor.null ν v d := by
  intro α q
  have b : LipschitzWith k v := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    exact le_of_tendsto ((p x).dist (p y)) (.of_forall fun n => (zoom_lip a (h n)).dist_le_mul x y)
  apply vanishing (fun n => zoom_lip a (h n)) b p
  intro n
  apply mem_null.mpr
  have w := (ν.quasiMeasurePreserving_smul (h n).ne').ae
    ((mem_null.mp q).and a.ae_differentiableAt)
  filter_upwards [w] with x m z
  rw [minor,derivative (h n) m.2]
  exact m.1 z

variable [LocallyCompactSpace G] [IsIsometricSMul G G]

theorem transfer (P : Horizontal e D V) (a : LipschitzWith k f) {u : E → V}
    (p : ∀ z, Tendsto (fun n => P.p (blow D f n z)) filter (𝓝 (u z))) :
    WeakMinor.null ν (P.p ∘ f) d ≤ WeakMinor.null ν u d := by
  obtain ⟨_,m⟩ := P.proj_lip
  apply zoom_limit (m.comp a) (fun n => inv_pos.mpr (pos n)) (U := filter)
  intro z
  simpa only [zoom,inv_inv,Function.comp_apply,project] using p z

end QINilpotent.PaperII.Horizon
