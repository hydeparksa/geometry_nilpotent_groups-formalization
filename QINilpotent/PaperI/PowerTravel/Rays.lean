module

public import QINilpotent.PaperI.PowerTravel.Product

/-! A power estimate on each physical flow is enough for the box convention, with the specified length of each letter. -/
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

theorem steps_of_rays [Fintype ι] (letters : Letters σ e w a) (hf : Scaling.Additive S f)
    (reg : Areas.Regular f)
    (ray : ∀ j, ∃ b : ℝ, a j*b ≤ d ∧ RayPower e (fun x p => size p (f x)) (w j) b) :
    CostOn (steps e w) d (sample σ f) := by
  choose b le K hK bound using ray
  have hh : Allowance (fun p => ∑ j, K j p) :=
    Allowance.sum (fun j _ => hK j)
  refine ⟨_,hh,fun n x hx => ⟨(reg _).target,fun p hp ht => ?_⟩⟩
  rcases hx with rfl | hx
  · rw [sample,map_one,hf.one,Scaling.zero]
    exact mul_nonneg (hh.nonneg _) (by positivity)
  obtain ⟨j,t,ht',rfl⟩ := mem_iUnion.mp hx
  have hn : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
  have he := Real.one_le_rpow hn (letters.positive j).le
  have hu : |t * (2^n:ℝ)^(a j)| ≤ (2^n:ℝ)^(a j) := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (2^n:ℝ)^(a j))]
    exact mul_le_of_le_one_left (by positivity) (abs_le.mpr ht')
  have h := bound j _ he _ hu p hp ht
  rw [← Real.rpow_mul (by positivity)] at h
  simp only [sample,letters.exp,zpow_natCast]
  exact h.trans (mul_le_mul (Finset.single_le_sum (f := fun k => K k p)
    (fun k _ => (hK k).nonneg p) (Finset.mem_univ j))
      (Real.rpow_le_rpow_of_exponent_le hn (le j)) (by positivity) (hh.nonneg p))

theorem box_of_rays [IsTopologicalGroup G] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ L] {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ}
    (H : Stratified e δ i c) [Fintype ι] (v : Basis ι ℝ V)
    (letters : Letters σ e (fun j => i (v j)) a)
    (P : Spatial S) (hf : Scaling.Additive S f) (reg : Areas.Regular f)
    (ray : ∀ j, ∃ b : ℝ, a j*b ≤ d ∧ RayPower e (fun x p => size p (f x)) (i (v j)) b) :
    BoxCost d (sample σ f) :=
  sample_box H v P hf (steps_of_rays letters hf reg ray)

end QINilpotent.PaperI.Powers
