module

public import QINilpotent.PaperI.LoopDefect.Theorem

/-! A uniform bound on the positive half of each arm suffices for the old box estimate in the drift argument. -/
@[expose] public section
namespace QINilpotent.PaperI.Loops
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers

variable {Ω G L : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {σ : DyadicLaw G} {d r : ℝ} {f : G → Hilbert μ}
    (P : Spatial S) (h1 : f 1 = 0) (err : Returns.DefectCost σ S f r) (hr : r ≤ d)

variable [IsTopologicalGroup G]
include P err hr

omit [IsTopologicalGroup G] in
theorem product_cost {B C : Set G} (hB : IsCompact B) (hC : IsCompact C)
    (hx : CostOn B d (sample σ f)) (hy : CostOn C d (sample σ f)) :
    CostOn (B*C) d (sample σ f) := by
  obtain ⟨I,hI,b⟩ := hx
  obtain ⟨J,hJ,c⟩ := hy
  obtain ⟨K,hK,k⟩ := (err _ (hB.prod hC)).raise hr
  refine ⟨_,(hI.add hJ).add hK,?_⟩
  rintro n _ ⟨x,hx,y,hy,rfl⟩
  have hh : Bound (fun p => J p*(2^n:ℝ)^d) (S.T (σ.act n x) (sample σ f n y)) :=
    ⟨P.all _ (c n y hy).all,fun p hp ht =>
      (P.size_eq _ _ p).le.trans ((c n y hy).le _ hp ht)⟩
  have ht := ((b n x hx).add hh).add (k n (x,y) ⟨hx,hy⟩)
  have he (x y z : Hilbert μ) : y + z + (x-y-z) = x := by abel
  simp only [Returns.defect,sample,he] at ht
  rw [sample,map_mul]
  exact ht.mono fun _ => by rw [add_mul,add_mul]

include h1

theorem inverse_cost (X : L)
    (h : CostOn (Icc (0:ℝ) 1) d (fun n t => sample σ f n (e.exp (t • X)))) :
    CostOn (Icc (0:ℝ) 1) d (fun n t => sample σ f n (e.exp ((-t) • X))) := by
  let g (t : ℝ) := e.exp (t • X)
  have hc : Continuous g := e.exp.continuous.comp (continuous_id.smul continuous_const)
  let p (t : ℝ) := ((g t)⁻¹,g t)
  have hp : Continuous p := hc.inv.prodMk hc
  have hh := ((err _ (isCompact_Icc.image hp : IsCompact (p '' Icc 0 1))).raise hr).comp
    (D := Icc (0:ℝ) 1) (i := fun _ => p) (fun _ _ ht => mem_image_of_mem p ht)
  refine ((CostOn.zero.sub hh).sub (h.shift P fun n t => σ.act n (g t)⁻¹)).congr ?_
  intro n t _
  dsimp only [p,g,Returns.defect,sample]
  rw [← map_mul,inv_mul_cancel,map_one,h1,neg_smul,e.neg]
  abel

end QINilpotent.PaperI.Loops
