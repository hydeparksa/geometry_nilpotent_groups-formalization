module

public import QINilpotent.PaperII.Horizon.Conclusion

/-! Vanishing on a dense family of leaves extends to every
leaf by weak continuity. Rescaling at zero now gives the same
identity at every point with a horizontal block. -/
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
variable {A : V →ₗ[ℝ] V}

omit [MeasurableSpace E] [BorelSpace E] in
theorem uniform (H : Stratified e D i c) (a : LipschitzWith k B) (p : Flat e i T) :
    ∃ C : ℝ≥0, ∀ x, LipschitzWith C (first H B T x) := by
  obtain ⟨K,b⟩ := p.lip H 1
  obtain ⟨_,u⟩ := H.horizontal.proj_lip
  have t (x : G) : LipschitzWith K (sheet e i T x) := by
    apply LipschitzWith.of_dist_le_mul
    intro v w
    simpa only [sheet,dist_mul_left] using b.dist_le_mul v w
  exact ⟨_,fun x => u.comp (a.comp (t x))⟩

theorem all_leaves (H : Stratified e D i c) (a : LipschitzWith k B) (p : Flat e i T)
    (h : Dense {y | α ∈ WeakMinor.null ν (first H B T y) d}) (x : G) :
    α ∈ WeakMinor.null ν (first H B T x) d := by
  obtain ⟨y,m,t⟩ := mem_closure_iff_seq_limit.mp (h x)
  obtain ⟨C,c⟩ := uniform H a p
  refine vanishing (U := atTop) (fun n => c (y n)) (c x) ?_ m
  intro z
  exact ((H.horizontal.cont.comp (a.continuous.comp
    (continuous_id.mul (continuous_const (y := e.exp (i (T z))))))).tendsto x).comp t

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsIsometricSMul G G]
    [LocallyCompactSpace G] [FiniteDimensional ℝ V] in
theorem tangent (m : blockAt H.horizontal B x A) (T : E →L[ℝ] V) (z : E) :
    Tendsto (fun n => zoom (scale n) (first H B T x) z) filter (𝓝 (A (T z))) := by
  obtain ⟨M,t,_,v⟩ := m
  have w := (H.horizontal.cont.tendsto _).comp ((t (H.horizontal.lift (T z))).comp shrink)
  rw [v,show H.horizontal.p (H.horizontal.lift (A (T z))) = _ from H.horizontal.proj _] at w
  apply w.congr'
  filter_upwards with n
  rw [Function.comp_apply,Function.comp_apply,projected_rescale _ _ _ (pos n)]
  unfold Horizontal.lift
  rw [H.horizontal.dilate (pos n)]
  simp only [zoom,first,Function.comp_apply,sheet,map_zero,e.zero,mul_one,map_smul]
  rfl

theorem at_block (a : LipschitzWith k B) (p : Flat e i T) (m : blockAt H.horizontal B x A)
    (h : Dense {y | α ∈ WeakMinor.null ν (first H B T y) d}) (w : Fin d → E) :
    α (fun i => A (T (w i))) = 0 := by
  let L := A.toContinuousLinearMap.comp T
  obtain ⟨_,b⟩ := uniform H a p
  have q : α ∈ WeakMinor.null ν L d :=
    zoom_limit (b x) pos (tangent m T) (all_leaves H a p h x)
  obtain ⟨z,t⟩ := (mem_null.mp q).exists
  have v := t w
  rw [minor,L.fderiv] at v
  exact v

end QINilpotent.PaperII.Horizon
