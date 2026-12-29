module

public import QINilpotent.PaperI.ScaleLimit.Homomorphism

/-! Comparison of consecutive scales intertwines the two doubling operators. -/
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
variable {F P Q} {Φ : L → M} (s : F.Limit P Q Φ)
namespace Limit
include s

omit [FiniteDimensional ℝ L] in
theorem doubling (x : L) : Φ (P.dil 2 x) = Q.dil 2 (Φ x) := by
  apply (s.fixed (P.dil 2 x)).unique
  have h := (s.fixed x).comp (tendsto_add_atTop_nat 1)
  have k := h.linear (Q.dil 2)
  apply k.congr
  refine Eventually.of_forall fun n => Eventually.of_forall fun ω => ?_
  have hi : (dy (n+1))⁻¹ = (dy n)⁻¹ * 2 := by rw [dy_step,mul_inv_rev,one_div,inv_inv]
  have hs : 2 * dy (n+1) = dy n := by rw [dy_step,← mul_assoc]; norm_num
  simp only [scaled,arg,Q.dil_dil,P.dil_dil,hs,hi]

theorem off_diagonal (i j : ℕ) (h : i ≠ j) (x : L) :
    Q.pr j (Φ (P.pr i x)) = 0 := by
  have hh := congrArg (Q.pr j) (s.doubling (P.pr i x))
  rw [P.dil_pr,Q.pr_dil,← s.linear_apply,map_smul,map_smul,s.linear_apply] at hh
  have hn : (2 : ℝ)^(i+1) ≠ 2^(j+1) :=
    (pow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).injective.ne (by omega)
  exact (smul_eq_zero.mp (show ((2 : ℝ)^(i+1) - 2^(j+1)) • Q.pr j (Φ (P.pr i x)) = 0 by
    rw [sub_smul,hh,sub_self])).resolve_left (sub_ne_zero.mpr hn)

end Limit
end Cocycle

end QINilpotent.PaperI.Scaling
