module

public import QINilpotent.PaperI.AreaLetter.Products

/-! A single stationary field replaces the area density on all compact boxes at once. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

open Estimates Transfer PaperII.Weak Measure

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {X : L}
    {a d u v w r s l m : ℝ} {S : Action G (Hilbert μ)} {σ : DyadicLaw G}
    {x y z : Hilbert μ} {f k : G → Hilbert μ}

namespace Letter
variable (I : Letter e σ S X a)

variable [IsProbabilityMeasure μ]

theorem area_difference (hx : All x) (hy : All y) {b : Hilbert μ} (hb : All b)
    (H : Hilbert μ) (g : G) (t : ℝ) :
    total (fun s => product (incoming S I.flow g b x s) (S.T g (I.flow.T s y)) -
      S.T g (I.flow.T s H)) t =
      product b (S.T g (I.flow.primitive t y)) +
        S.T g (I.flow.area x y t - I.flow.primitive t H) := by
  have ha := ((incoming_regular I.spatial I.flow hb hx g).product
    ((I.flow.orbit hy).spatial I.spatial g)).continuous
  have hh := (S.T g).continuous.comp (I.flow.continuous H)
  unfold total
  erw [intervalIntegral.integral_sub (ha.intervalIntegrable _ _) (hh.intervalIntegrable _ _),
    incoming_area I.spatial I.flow hb hx hy,
    (S.T g).intervalIntegral_comp_comm ((I.flow.continuous H).intervalIntegrable _ _),
    map_sub (S.T g) (I.flow.area x y t) (I.flow.primitive t H),add_sub_assoc]
  rfl

theorem replacement (hx : PolyMoments μ x) (hy : PolyMoments μ y)
    (hf : Velocity e S X f x) (b : BoxCost u (sample σ f)) (fx : I.flow.Fresh r x)
    (fy : I.flow.Fresh v y) (hi : u+a*v ≤ d) (he : a*w ≤ d)
    (hw : 0 < w) (hl : w < 1) (hp : r+v ≤ w) :
    ∃ H : Hilbert μ, PolyMoments μ H ∧ LineCost e X (d-a)
      (fun n g => product (sample σ f n g) (shifted σ S y n g) - shifted σ S H n g) := by
  obtain ⟨H,hH,hA⟩ := I.flow.area_replacement hx hy fx fy hw hl hp
  let i (n : ℕ) (g : G) := σ.act n g
  let A (n : ℕ) (g : G) (t : ℝ) :=
    product (incoming S I.flow (i n g) (sample σ f n g) x t) (S.T (i n g) (I.flow.T t y)) -
      S.T (i n g) (I.flow.T t H)
  refine ⟨H,hH,LineCost.of_profile (A := A) (a := a) (fun n g t => ?_) (fun B hB => ?_)⟩
  · rw [I.profile hf,I.orbit,I.orbit]
  · have hf' := b B hB
    have h1 := (hf'.incoming.product (fy.fresh I.nonneg I.spatial B i)).raise hi
    have h2 := (hA.fresh I.nonneg I.spatial B i).raise he
    exact (h1.add h2).congr fun n p h =>
      (I.area_difference hx.all hy.all (hf'.all n h.1) H _ _).symm

end Letter

end QINilpotent.PaperI.Areas
