module

public import QINilpotent.PaperI.ReturnDrift.Box
public import Mathlib.Analysis.Convex.PartitionOfUnity
public import Mathlib.Topology.EMetricSpace.Paracompact

/-! Paper I §4. A rough increment differs from a continuous map by a term of the same cost as its two-box defect. This reduction uses a partition of unity at a single physical scale. -/
@[expose] public section
namespace QINilpotent.PaperI.Returns
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

open Scaling Measure Estimates Transfer
open PaperII (Dilations Stratified)
open Areas (Bound BoxCost sample sample_cont paired shifted shifted_cont atHeight atHeight_apply)

variable {G L V ι : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {σ : DyadicLaw G} {w : ι → L} {a : ι → ℝ}
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Action G (Hilbert μ)} {x y : Hilbert μ} {f : G → Hilbert μ}
    {s : ℝ} {α : ι → Hilbert μ}

variable [IsTopologicalGroup G] [FiniteDimensional ℝ L]
    {C ρ d : ℝ} {F : G → Hilbert μ}

omit [FiniteDimensional ℝ L] in
theorem continuous_approx (e : ExpChart G L) (f : G → Hilbert μ) :
    ∃ F : G → Hilbert μ, Continuous F ∧
      ∀ g, F g ∈ convexHull ℝ (f '' {y : G | g⁻¹ * y ∈ disc e 1}) := by
  let A := fun g : G => convexHull ℝ (f '' {y : G | g⁻¹ * y ∈ disc e 1})
  have near (x : G) : ∃ c, ∀ᶠ g in 𝓝 x, c ∈ A g := by
    refine ⟨f x,?_⟩
    have r : Continuous (fun g : G => ‖e.exp.symm (g⁻¹*x)‖) :=
      (e.exp.symm.continuous.comp (continuous_inv.mul continuous_const)).norm
    have eq : ‖e.exp.symm (x⁻¹*x)‖ = 0 := by
      rw [inv_mul_cancel,← e.zero,e.exp.symm_apply_apply,norm_zero]
    filter_upwards [r.continuousAt.eventually (gt_mem_nhds (eq.trans_lt zero_lt_one))]
      with g hg
    exact subset_convexHull ℝ _ ⟨x,le_of_lt hg,rfl⟩
  obtain ⟨F,hF⟩ := exists_continuous_forall_mem_convex_of_local_const
    (fun _ => convex_convexHull ℝ _) near
  exact ⟨F,F.continuous,hF⟩

omit [IsTopologicalGroup G] [FiniteDimensional ℝ L] in
theorem convex_bound {K : ℝ≥0∞ → ℝ} (y : Hilbert μ) :
    Convex ℝ {x : Hilbert μ | Bound K (x-y)} := by
  intro u hu v hv a b ha hb hab
  have he : a • u + b • v - y = a • (u-y) + b • (v-y) := by
    rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,hab,one_smul]
  change Bound K _
  rw [he]
  refine ((Bound.scale hu ha).add (Bound.scale hv hb)).mono fun p => ?_
  rw [← add_mul,hab,one_mul]

omit [IsTopologicalGroup G] in
theorem cost_approx (r : Shrinks σ e C ρ) (hs : 0 ≤ s)
    (P : Spatial S) (old : BoxCost d (sample σ f)) (err : DefectCost σ S f s)
    (u : ∀ g, F g ∈ convexHull ℝ (f '' {y : G | g⁻¹ * y ∈ disc e 1})) :
    BoxCost s (sample σ (F-f)) := by
  intro B hB
  obtain ⟨K,hK,b⟩ := old _ (compact_disc e 1)
  obtain ⟨J,hJ,z⟩ := err _ (hB.prod (compact_disc e (C*1)))
  refine ⟨_,hJ.add hK,fun n x hx => ?_⟩
  let g := σ.act (n : ℤ) x
  let M := fun p => (J p + K p)*(2^n:ℝ)^s
  change Bound M (F g - f g)
  refine convexHull_min ?_ (convex_bound (K := M) (f g)) (u g)
  rintro _ ⟨y,hy,rfl⟩
  let t := g⁻¹ * y
  have ht : t ∈ disc e 1 := hy
  have hr : σ.act (-(n:ℤ)) t ∈ disc e (C*1) := by
    simpa only [zero_sub] using (r.box (R := 1) zero_le_one
      (i := 0) (j := n) (by omega) ht).2
  have v := z n (x,σ.act (-(n:ℤ)) t) ⟨hx,hr⟩
  change Bound _ (defect S f g (σ.act (n:ℤ) (σ.act (-(n:ℤ)) t))) at v
  rw [σ.cancel] at v
  have w : Bound K (f t) := by
    simpa only [sample,Nat.cast_zero,σ.zero,pow_zero,Real.one_rpow,mul_one] using b 0 t ht
  have u' : Bound K (S.T g (f t)) :=
    ⟨P.all _ w.all,fun p hp ht => (P.size_eq _ _ p).le.trans (w.le p hp ht)⟩
  have eq : f y - f g = defect S f g t + S.T g (f t) := by
    rw [defect,sub_add_cancel,show g * t = y from mul_inv_cancel_left g y]
  change Bound M (f y - f g)
  rw [eq]
  refine (v.add u').mono fun p => ?_
  dsimp [M]
  rw [add_mul]
  exact add_le_add le_rfl (le_mul_of_one_le_right (hK.nonneg _)
    (Real.one_le_rpow (one_le_pow₀ (by norm_num)) hs))

end QINilpotent.PaperI.Returns
