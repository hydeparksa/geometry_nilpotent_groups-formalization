module

public import QINilpotent.PaperI.AreaCritical.Shift
public import QINilpotent.PaperI.LoopKappa.Ray

/-! The compact error controls all individual moments as well as the square integral. This also recovers the critical half-power on the vertical ray. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open PaperII Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak
open Estimates Transfer Areas Measure
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {σ : DyadicLaw G} {S : Action G (Hilbert μ)}
    {Y Z : L} {a s : ℝ} {x : Hilbert μ} {f : G → Hilbert μ}
    {p d : ℕ → Hilbert μ}

variable {K : ℝ≥0∞ → ℝ} {y : Hilbert μ}

theorem Bound.dominated (h : Bound K x) (le : |y| ≤ x) : Bound K y := by
  have he := (abs_le_ae le).mono fun _ hb => hb.trans (le_abs_self _)
  have hm := (Lp.memLp y).aestronglyMeasurable
  exact ⟨fun p ht => (h.all _ ht).mono hm he,fun p hp ht =>
    (lp_le_ae hm (h.all _ ht) he).trans (h.le p hp ht)⟩

theorem CompactError.cost (P : Spatial S)
    (h : CompactError σ S (normalised σ s f)) : BoxCost s (sample σ f) := by
  obtain ⟨b,hb,d⟩ := h
  obtain ⟨K,hK,bk⟩ := hb.raw.bounded.bound
  intro B hB
  obtain ⟨M,hM,he⟩ := d B hB
  obtain ⟨J,hJ,mj⟩ := hM.raw.bounded.bound
  refine ⟨_,hJ.add hK,fun n g hg => ?_⟩
  have hx : Bound K (shifted σ S (b n) n g) := by
    refine ⟨P.all _ (hb.all n),fun p hp ht => ?_⟩
    rw [shifted,P.size_eq]
    exact bk n p hp ht
  have hm : Bound J (M n) := ⟨hM.all n,mj n⟩
  have hh := ((hm.add hx.abs).dominated (he n g hg)).scale (show 0 ≤ (2^n:ℝ)^s by positivity)
  rw [normalised,smul_inv_smul₀ (by positivity : (2^n:ℝ)^s ≠ 0)] at hh
  exact hh.mono fun _ => (mul_comm _ _).le

theorem Letter.fresh_vertical [IsProbabilityMeasure μ] (I : Letter e σ S Z (2*s))
    (hs : 0 < s) (hx : All x) (hz : f 1 = 0)
    (vel : Velocity e S Z f x) (hb : BoxCost s (sample σ f)) :
    I.flow.Fresh (1/2) x := by
  obtain ⟨J,hJ,b⟩ := Loops.ray_of_box I hb (by positivity)
    (show (0:ℝ) ≤ 1/2 by norm_num) (by linarith)
  refine ⟨J,hJ,fun R hR t ht => ?_⟩
  have he : f (e.exp (t • Z)) = I.flow.primitive t x := by
    simpa only [one_mul,incoming,hz,S.one,zero_add] using I.increment vel 1 t
  refine ⟨(I.flow.regular hx).all t,fun p hp he' => ?_⟩
  dsimp only
  rw [← he]
  exact b _ hR _ (by rw [abs_of_nonneg ht.1]; exact ht.2) p hp he'

end QINilpotent.PaperI.Areas
