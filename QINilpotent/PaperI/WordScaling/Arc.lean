module

public import QINilpotent.PaperI.ConeIdentification.Theorem

/-! The canonical lift commutes with positive rescaling of the first path. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Filter Topology
open scoped NNReal ContDiff Pointwise

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G] [IsIsometricSMul G G]
    {D : Dilations G} {K J : ℝ≥0}
variable {L V : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {c : ℕ} (H : Stratified e D i c)
    [FiniteDimensional ℝ L]
    [FiniteDimensional ℝ V]
variable {u : ℝ → V} (hu : LipschitzWith K u)

include hu in
theorem arc_smul {r : ℝ} (hr : 0 < r) (s : ℝ) :
    arc H (fun t => r • u t) s = D.δ r (arc H u s) := by
  let R : ℝ≥0 := ⟨r,hr.le⟩
  have hh : LipschitzWith (R*K) (fun t => r • u t) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_smul₀,Real.norm_of_nonneg hr.le,NNReal.coe_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hu.dist_le_mul x y) hr.le
  obtain ⟨h₀,⟨_,hl⟩,hp⟩ := arc_spec H hh
  obtain ⟨h₁,⟨_,hm⟩,hq⟩ := arc_spec H hu
  have hd : LipschitzWith R (D.δ r) := LipschitzWith.of_dist_le_mul fun x y => (D.scale hr x y).le
  refine congrFun (lifts_eq H hl (hd.comp hm) (by simp [h₀,h₁]) (fun t => ?_)) s
  rw [hp,Function.comp_apply,H.horizontal.scale hr,hq,smul_sub]

end QINilpotent.PaperI.Geometry
