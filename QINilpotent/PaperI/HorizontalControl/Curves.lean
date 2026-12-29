module

public import QINilpotent.PaperI.HorizontalControl.Uniform

/-! Recovering the full Lipschitz bound from the first projection and qualitative bounds along lines. -/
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
variable {N M W : Type*} [Group N] [MetricSpace N] [IsTopologicalGroup N] [IsIsometricSMul N N]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {d : ExpChart N M} {j : W →ₗ[ℝ] M} {D' : Dilations N} {m : ℕ}
    (T : Stratified d D' j m)

def Along (P : Horizontal e D V) (F : G → N) : Prop :=
  ∀ x v, ∃ K, LipschitzWith K (F ∘ path P x v)

omit [Group N] [FiniteDimensional ℝ L] [FiniteDimensional ℝ V] [IsTopologicalGroup G]
    [FiniteDimensional ℝ M] [FiniteDimensional ℝ W] [IsTopologicalGroup N] [IsIsometricSMul N N] in
theorem along_lip (P : Horizontal e D V) {F : G → N} (hf : LipschitzWith K F) : Along P F := by
  intro x v
  obtain ⟨_,h⟩ := path_lip P x v
  exact ⟨_,hf.comp h⟩

theorem full_control (A : ℝ≥0) :
    ∃ B : ℝ≥0, ∀ F : G → N, Along H.horizontal F →
      LipschitzWith A (T.horizontal.p ∘ F) → LipschitzWith B F := by
  obtain ⟨C,hC⟩ := lift_bound T.horizontal
  obtain ⟨R,hR⟩ := lift_bound H.horizontal
  obtain ⟨B,hB⟩ := line_control (Z := N) H (C * (A * R))
  refine ⟨B,fun F hF hp => hB F fun x v => ?_⟩
  let L := nnDist 1 (H.horizontal.lift v)
  have hl : LipschitzWith L (path H.horizontal x v) := by
    have hh := (H.horizontal.lines ⊤).lip ⟨v,Submodule.mem_top⟩
    simpa only [Horizontal.lines,one_smul,one_mul,L,Function.comp_def] using!
      (isometry_mul_left x).lipschitzWith.comp hh
  obtain ⟨_,hf⟩ := hF x v
  have hh := (curve_bound T hC hf (hp.comp hl)).dist_le_mul 0 1
  have hs : dist (F x) (F (x * H.horizontal.lift v)) ≤ C * (A * (L:ℝ)) := by
    simpa only [Function.comp_apply,path,zero_smul,one_smul,Horizontal.lift,map_zero,e.zero,mul_one,
      NNReal.coe_mul,dist_zero_left,norm_one] using hh
  rw [NNReal.coe_mul,NNReal.coe_mul,mul_assoc,mul_assoc]
  exact hs.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hR v) A.coe_nonneg)
    C.coe_nonneg)

end QINilpotent.PaperI.Geometry
