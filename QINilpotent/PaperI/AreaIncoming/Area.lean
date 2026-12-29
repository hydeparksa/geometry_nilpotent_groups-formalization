module

public import QINilpotent.PaperI.AreaIncoming.Costs

/-! An area on a line with incoming values, before and after stationary replacement. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

variable {X Y : Type*} {B : Set X} {D : Set Y} {u v d : ℝ} {f g : ℕ → X → Hilbert μ}
variable {G : Type*} [Group G] {S : Action G (Hilbert μ)}
    {x y z : Hilbert μ} {a w r s l m : ℝ} [IsProbabilityMeasure μ]
    (P : Spatial S) (U : Flow μ) (i : ℕ → X → G)

noncomputable def areaOn (S : Action G (Hilbert μ)) (U : Flow μ) (i : ℕ → X → G)
    (a : ℝ) (f : ℕ → X → Hilbert μ) (x y : Hilbert μ) (n : ℕ) (p : X × ℝ) :=
  ∫ t in (0:ℝ)..(2^n:ℝ)^a*p.2,
    product (incoming S U (i n p.1) (f n p.1) x t) (S.T (i n p.1) (U.T t y))

include P

theorem areaOn_cost (ha : 0 ≤ a) (hx : All x) (hy : All y) (hf : CostOn B u f)
    (fy : U.Fresh v y) (hA : ArmCost w (U.area x y)) (hi : u+a*v ≤ d) (he : a*w ≤ d) :
    CostOn (B ×ˢ Icc (0:ℝ) 1) d (areaOn S U i a f x y) := by
  refine (((hf.incoming.product (fy.fresh ha P B i)).raise hi).add
    ((hA.fresh ha P B i).raise he)).congr (fun n p hp => ?_)
  exact (incoming_area P U (hf.all n hp.1) hx hy _ _).symm

theorem areaOn_replacement (ha : 0 ≤ a) (hx : PolyMoments μ x) (hy : PolyMoments μ y)
    (hf : CostOn B u f) (fx : U.Fresh r x) (fy : U.Fresh v y) (hi : u+a*v ≤ d)
    (he : a*w ≤ d) (hw : 0 < w) (hl : w < 1) (hp : r+v ≤ w) :
    ∃ H : Hilbert μ, PolyMoments μ H ∧ CostOn (B ×ˢ Icc (0:ℝ) 1) d
      (fun n p => areaOn S U i a f x y n p -
        S.T (i n p.1) (U.primitive ((2^n:ℝ)^a*p.2) H)) := by
  obtain ⟨H,hH,hA⟩ := U.area_replacement hx hy fx fy hw hl hp
  refine ⟨H,hH,(((hf.incoming.product (fy.fresh ha P B i)).raise hi).add
    ((hA.fresh ha P B i).raise he)).congr (fun n p hp => ?_)⟩
  rw [areaOn,incoming_area P U (hf.all n hp.1) hx.all hy.all,map_sub,add_sub_assoc]

end QINilpotent.PaperI.Areas
