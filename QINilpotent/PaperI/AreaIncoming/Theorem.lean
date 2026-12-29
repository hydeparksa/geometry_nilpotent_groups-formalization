module

public import QINilpotent.PaperI.AreaIncoming.Area

/-! Dyadic costs for a full cubic integral, allowing distinct exponents on the incoming values. -/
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

noncomputable def cubicOn (S : Action G (Hilbert μ)) (U : Flow μ) (i : ℕ → X → G)
    (a : ℝ) (f g : ℕ → X → Hilbert μ) (x y z : Hilbert μ) (n : ℕ) (p : X × ℝ) :=
  ∫ t in (0:ℝ)..(2^n:ℝ)^a*p.2,
    product (incoming S U (i n p.1) (f n p.1) x t)
      (product (incoming S U (i n p.1) (g n p.1) y t) (S.T (i n p.1) (U.T t z)))

include P in
theorem cubicOn_cost (ha : 0 ≤ a) (hx : All x) (hy : All y) (hz : All z)
    (hf : CostOn B u f) (hg : CostOn B v g) (fz : U.Fresh w z)
    (hA : ArmCost r (U.area y z)) (hB : ArmCost s (U.area x z))
    (hC : ArmCost l (U.cubic x y z))
    (hc : a*l ≤ d) (hi : u+a*r ≤ d) (hj : v+a*s ≤ d) (he : u+v+a*w ≤ d) :
    CostOn (B ×ˢ Icc (0:ℝ) 1) d (cubicOn S U i a f g x y z) := by
  have hh := (hC.fresh ha P B i).raise hc
  have h1 := (hf.incoming.product (hA.fresh ha P B i)).raise hi
  have h2 := (hg.incoming.product (hB.fresh ha P B i)).raise hj
  have h3 := ((hf.incoming.product hg.incoming).product (fz.fresh ha P B i)).raise he
  refine (hh.add (h1.add (h2.add h3))).congr (fun n p hp => ?_)
  exact (incoming_cubic P U (hf.all n hp.1) (hg.all n hp.1) hx hy hz _ _).symm

end QINilpotent.PaperI.Areas
