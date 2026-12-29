module

public import QINilpotent.PaperI.ExteriorCost.Charge
public import QINilpotent.PaperI.AreaLetter.Products
public import QINilpotent.PaperI.AreaWindow.Product
public import QINilpotent.PaperI.AreaCosts.Theorem

/-! On the vertical arm the incoming regular coordinate can be more
expensive than its fresh increments. We bound these two contributions separately. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Exterior
open Cuts Mark Scaling Areas Transfer
variable {Ω G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] {S : Action G (Hilbert μ)} {A L : Type*} [Group A] [MetricSpace A]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart A L}
    [MeasurableSpace A] [BorelSpace A] [MeasurableSpace L]
    {ν : Measure A} [IsHaarMeasure ν] {σ : DyadicLaw A}
    {r : A →* G} {u v d : ℝ} {f g : G → Hilbert μ}
variable [IsProbabilityMeasure μ] [IsTopologicalGroup A]
    [TopologicalSpace G] (P : Spatial S) (strong : S.Strong) (hr : Continuous r)
    {x y : Hilbert μ} {X : L} {a b : ℝ}

noncomputable def incomingCost (a : ℝ) := max (17/12) (a * (5/24))

theorem incoming_lt (ha : 4 < a) : incomingCost a + a*(17/24) < a+1 := by
  unfold incomingCost
  rcases max_choice (17/12:ℝ) (a * (5/24)) with h|h <;> rw [h] <;> linarith

theorem incoming_sq (ha : 4 < a) (hb : b ≤ 3) (le : b+2 ≤ a) :
    incomingCost a + incomingCost a < 1+a-b := by
  unfold incomingCost
  rcases max_choice (17/12:ℝ) (a * (5/24)) with h|h <;> rw [h] <;> linarith

omit [TopologicalSpace G] in
theorem Charge.area [SFinite ν] [ν.IsMulRightInvariant]
    (law : smoothLaw e) (I : Letter e σ (Transfer.pull S r) X a) (ha : 4 < a)
    (hx : PolyMoments μ x) (hy : PolyMoments μ y)
    (h : Areas.Regular (f ∘ r)) (vel : Velocity e (Transfer.pull S r) X (f ∘ r) x)
    (box : BoxCost (incomingCost a) (sample σ (f ∘ r)))
    (fx : I.flow.Fresh (5/24) x) (fy : I.flow.Fresh (17/24) y) :
    Charge e ν σ r 1 (multiplied f S y) := by
  let m := incomingCost a
  obtain ⟨w,hw,hh⟩ := exists_between (show max a (m+a*(17/24)) < a+1 from
    max_lt (by linarith) (incoming_lt ha))
  have pos : 0 < a := by linarith
  have one : 1 < w/a := (one_lt_div pos).mpr ((le_max_left _ _).trans_lt hw)
  have he := I.flow.area_cost hx hy fx fy one (by linarith)
  have q := I.area hx.all hy.all vel box fy he ((le_max_right _ _).trans_lt hw).le
    (mul_div_cancel₀ w pos.ne').le
  have hc := (h.product (orbit_regular I.spatial I.strong hy.all)).continuous
  exact ⟨_,(q.strict ν law (sample_cont σ hc) (by linarith : w-a < 1) _).high⟩

omit [IsTopologicalGroup A] in
theorem Charge.corrected (h : Areas.Regular (f ∘ r)) (hy : PolyMoments μ y)
    (box : BoxCost (incomingCost a) (sample σ (f ∘ r))) (t : ℝ)
    (ha : 4 < a) (hb : b ≤ 3) (le : b+2 ≤ a)
    (P : Spatial S) (strong : S.Strong) (hr : Continuous r) :
    Charge e ν σ r (1+a-b) (Exterior.corrected f S y t) := by
  refine Charge.add ?_ ((Charge.product h h box box (incoming_sq ha hb le)).smul _)
  have p := pullSpatial P r
  have s := pullStrong strong hr
  have ht := incoming_sq ha hb le
  have hm : 0 ≤ incomingCost a :=
    le_trans (by norm_num) (le_max_left (17/12:ℝ) (a*(5/24)))
  exact Charge.product h (g := orbit S y) (orbit_regular p s hy.all) box
    (shifted_cost σ p hy) (by linarith)

include P strong hr in
theorem Charge.shift [FiniteDimensional ℝ L] [BorelSpace L] [ν.IsInvInvariant]
    {D q : ℝ} (t : Shrinks σ e D q) (law : smoothLaw e) (hν : IsAddHaarMeasure (ν.map e.exp.symm))
    (hx : PolyMoments μ x) (hd : 0 ≤ d) :
    Charge e ν σ r d (orbit S x) :=
  ⟨_,(t.tested_single (pullStrong strong hr) (pullSpatial P r) law hν hx).high.atHeight hd⟩

end Exterior

end QINilpotent.PaperI
