module

public import QINilpotent.PaperI.PowerTravel.Compact

/-! Spatiality makes the moment bound invariant under every shift in a bounded word. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure

variable {G L ι : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {w : ι → L}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Action G (Hilbert μ)} {σ : DyadicLaw G} {f : G → Hilbert μ}
    {d : ℝ} {a : ι → ℝ} {K : Set G}

theorem sample_product (P : Spatial S) (hf : Scaling.Additive S f)
    {B C : Set G} (h : CostOn B d (sample σ f)) (k : CostOn C d (sample σ f)) :
    CostOn (B*C) d (sample σ f) := by
  obtain ⟨I,hI,b⟩ := h
  obtain ⟨J,hJ,c⟩ := k
  refine ⟨_,hI.add hJ,?_⟩
  rintro n _ ⟨x,hx,y,hy,rfl⟩
  have hh : Bound (fun p => J p*(2^n:ℝ)^d) (S.T (σ.act n x) (sample σ f n y)) :=
    ⟨P.all _ (c n y hy).all,fun p hp ht =>
      (P.size_eq _ _ p).le.trans ((c n y hy).le _ hp ht)⟩
  unfold sample
  rw [map_mul,hf]
  exact ((b n x hx).add hh).mono fun p => by rw [add_mul]

theorem sample_power (P : Spatial S) (hf : Scaling.Additive S f)
    (h : CostOn K d (sample σ f)) (n : ℕ) :
    CostOn (K^n) d (sample σ f) := by
  induction n with
  | zero =>
    rw [pow_zero]
    refine ⟨_,Allowance.const 0 le_rfl,fun m x hx => ?_⟩
    simp only [show x = 1 from hx,sample,map_one,hf.one,zero_mul]
    exact .zero
  | succ n ih =>
    rw [pow_succ]
    exact sample_product P hf ih h

theorem sample_box [IsTopologicalGroup G] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ L] {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ}
    (H : Stratified e δ i c) [Fintype ι] (v : Basis ι ℝ V)
    (P : Spatial S) (hf : Scaling.Additive S f)
    (h : CostOn (steps e (fun j => i (v j))) d (sample σ f)) :
    BoxCost d (sample σ f) := by
  intro B hB
  obtain ⟨n,hn⟩ := steps_compact_box H v hB
  obtain ⟨J,hJ,b⟩ := sample_power P hf h n
  exact ⟨J,hJ,fun m x hx => b m x (hn hx)⟩

end QINilpotent.PaperI.Powers
