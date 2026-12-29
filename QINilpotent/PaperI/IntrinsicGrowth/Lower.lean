module

public import QINilpotent.PaperI.IntrinsicGrowth.Uniform

/-! Only lower coordinates enter the correction term. Their rescaled moments and the inverse scale are bounded. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise

variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {r : I → ℝ}
    {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {c : ℕ}
    {C : CentralFiltration e c} (P : Split C)

theorem power_sum {E J : Type*} [AddCommGroup E] [Module ℝ E] {a : ℝ}
    (s : Finset J) {x : J → I → Ω → E} (h : ∀ j ∈ s, Growth μ r a (x j)) :
    Growth μ r a (fun i ω => ∑ j ∈ s, x j i ω) := by
  intro l
  simp only [map_sum]
  exact WithPower.sum s (x := fun j i ω => l (x j i ω)) fun j hj => h j hj l

theorem inverse_scale [IsProbabilityMeasure μ] :
    Growth μ (fun _ : AtScale r => 0) 0 (fun z _ => z.R⁻¹) := by
  intro l
  refine ⟨fun z => HasMoments.const _,_,.const |l 1| (abs_nonneg _),fun z _ _ _ p hp _ => ?_⟩
  have hz := z.pos
  have eq : l z.R⁻¹ = z.R⁻¹ * l 1 := by
    simpa using l.map_smul z.R⁻¹ 1
  rw [lp_const (le_trans (by norm_num) hp),eq,Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity),
    Real.rpow_zero,mul_one]
  exact mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ z.one)

theorem lower_uniform {x : I → Ω → L} {k : ℕ}
    (h : ∀ j < k, Growth μ r (↑(j+1 : ℕ)) (fun i ω => P.pr j (x i ω))) :
    Growth μ (fun _ : AtScale r => 0) 0 (fun z ω => P.head k (P.dil z.R⁻¹ (x z.i ω))) := by
  simp only [← P.sum_lt,P.pr_dil]
  exact power_sum (Finset.range k) (x := fun j (z : AtScale r) ω =>
    z.R⁻¹ ^ (j+1) • P.pr j (x z.i ω))
    fun j hj => (uniform_at_scale (j+1)).mp (h j (Finset.mem_range.mp hj))

end QINilpotent.PaperI.Geometry
