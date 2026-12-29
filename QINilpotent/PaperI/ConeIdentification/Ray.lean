module

public import QINilpotent.PaperI.ConeIdentification.Leaf

/-! Ordinary dilations detect only the first symbol on each rescaled one-parameter subgroup. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Filter Topology
open scoped NNReal ContDiff Pointwise

open Scaling
variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {c : ℕ} {C : CentralFiltration e c}
    (P : Split C)
variable {I : Type*} {l : Filter I} {t : I → ℝ} (ht : Tendsto t l (𝓝[>] 0))
    {u v : I → G} {x y : L}

include ht in
omit [FiniteDimensional ℝ L] in
theorem views_ray (x : L) :
    Views P l t (fun j => e.exp ((t j)⁻¹ • x)) (P.pr 0 x) := by
  have hc (k : ℕ) :
      Tendsto (fun j => P.pr k (P.dil (t j) ((t j)⁻¹ • x))) l (𝓝 (P.pr k (P.pr 0 x))) := by
    have eq : P.pr k (P.pr 0 x) = (0:ℝ)^k • P.pr k x := by
      by_cases hk : k = 0
      · simp [hk]
      rw [P.pr_ne hk,zero_pow hk,zero_smul]
    rw [eq]
    apply (((tendsto_nhdsWithin_iff.mp ht).1.pow k).smul (tendsto_const_nhds (x := P.pr k x))).congr'
    filter_upwards [ht.eventually self_mem_nhdsWithin] with j hj
    rw [P.pr_dil,map_smul,smul_smul,pow_succ,mul_inv_cancel_right₀ (show t j ≠ 0 from
      (show 0 < t j from hj).ne')]
  simpa only [Views,e.exp.symm_apply_apply,P.sum] using
    tendsto_finsetSum (Finset.range c) (fun k _ => hc k)

variable {P}

theorem Views.first (h : Views P l t u x) :
    Tendsto (fun j => t j • P.project 0 (e.exp.symm (u j))) l (𝓝 (P.project 0 x)) := by
  apply (((P.project 0).continuous_of_finiteDimensional.tendsto x).comp h).congr'
  filter_upwards with j
  apply Subtype.ext
  change P.pr 0 (P.dil (t j) _) = t j • P.pr 0 _
  rw [P.pr_dil,zero_add,pow_one]

end QINilpotent.PaperI.Geometry
