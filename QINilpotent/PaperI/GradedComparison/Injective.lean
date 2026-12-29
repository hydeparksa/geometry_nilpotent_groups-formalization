module

public import QINilpotent.PaperI.GradedComparison.Pointwise

/-! The lower inequality excludes a kernel in the graded limit. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Filter Topology MeasureTheory
open scoped ENNReal Pointwise

variable {Ω G H M : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] {d : ExpChart H M}

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [TopologicalSpace G] [IsTopologicalGroup G] {e : ExpChart G L}
    {m : ℕ} {D : CentralFiltration d m}
    [FiniteDimensional ℝ M] [IsProbabilityMeasure μ]

namespace Cocycle
variable (F : Cocycle μ G d) {c : ℕ} {C : CentralFiltration e c}
    (P : Split C) (Q : Split D)
variable [FiniteDimensional ℝ L]
variable {B : Set G} {T : Set H} {K : ℕ}
variable {F P Q} {Φ : L → M} (s : F.Limit P Q Φ)
    (b : IsCompact B) (b₁ : B ∈ 𝓝 (1 : G)) (h : IsCompact T) (h₁ : T ∈ 𝓝 (1 : H))
    (hf : ∀ᵐ ω ∂μ, WordQI B T K (F.map ω))

namespace Limit

include s b b₁ h₁ hf

theorem ker {x : L} (hx : Φ x = 0) : x = 0 := by
  have t := s.pointwise x
  rw [hx] at t
  let g (z : ℕ × Ω) := P.atScale z.1 x
  have u : Split.Negligible (samples μ) Prod.fst T (fun z => F.map z.2 (g z)) := by
    apply Q.negligible h₁ (sample_index μ)
    exact t
  have a : Split.Negligible (samples μ) Prod.fst B g := by
    apply u.transfer (mem_of_mem_nhds b₁) (sample_index μ) (K := K)
    filter_upwards [sample_ae hf] with z hz
    exact fun r => hz.lower_one (g z) r
  have hz := P.vanish b (sample_index μ) a
  change Tendsto (fun z : ℕ × Ω => P.normal z.1 (P.atScale z.1 x)) (samples μ) (𝓝 0) at hz
  simp only [P.normal_atScale] at hz
  exact tendsto_nhds_unique tendsto_const_nhds hz

theorem injective : Function.Injective Φ := by
  intro x y he
  apply sub_eq_zero.mp
  apply s.ker b b₁ h₁ hf
  rw [← s.linear_apply,map_sub,s.linear_apply,s.linear_apply,he,sub_self]

end Limit
end Cocycle

end QINilpotent.PaperI.Scaling
