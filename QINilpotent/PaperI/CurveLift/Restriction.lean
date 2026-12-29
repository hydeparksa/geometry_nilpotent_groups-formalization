module

public import QINilpotent.PaperI.CurveLift.Leaf

/-! Restriction to the horizontal subgroup, including surjectivity. -/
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
    [FiniteDimensional ℝ V] (E : Submodule ℝ V)
    {F : H.horizontal.H E → G} (hf : LipschitzWith K F)
    (one : F 1 = 1) (hp : ∀ x, H.horizontal.p (F x) ∈ E)

include hf one hp

theorem into_leaf (x : H.horizontal.H E) : F x ∈ H.horizontal.H E := by
  let q (y : H.horizontal.H E) := F y ∈ H.horizontal.H E
  have inv (v : E) (y : H.horizontal.H E) :
      q (y * (H.leaf E).horizontal.lift v) = q y := by
    obtain ⟨_,lip⟩ := path_lip (H.leaf E).horizontal y v
    have m := curve_in_coset H E (hf.comp lip) (fun t => hp _) 1
    simp only [Function.comp_apply,path,zero_smul,one_smul,Horizontal.lift,map_zero,
      (H.leafChart E).zero,mul_one] at m
    apply propext
    let S := H.horizontal.H E
    let z := y * (H.leaf E).horizontal.lift v
    change (F y)⁻¹ * F z ∈ S at m
    constructor
    · intro hz
      have hh := S.mul_mem (show F z ∈ S from hz) (S.inv_mem m)
      simpa only [mul_inv_rev,inv_inv,mul_inv_cancel_left] using hh
    · intro hy
      have hh := S.mul_mem (show F y ∈ S from hy) m
      simpa only [mul_inv_cancel_left] using hh
  change q x
  rw [(H.leaf E).generates.constant inv x]
  change F 1 ∈ H.horizontal.H E
  rw [one]
  exact (H.horizontal.H E).one_mem

theorem leaf_equiv (hi : AntilipschitzWith J F) :
    ∃ B : H.horizontal.H E ≃ H.horizontal.H E, (∀ x, (B x).val = F x) ∧
      B 1 = 1 ∧ LipschitzWith K B ∧ LipschitzWith J B.symm := by
  let f (x : H.horizontal.H E) : H.horizontal.H E := ⟨F x,into_leaf H E hf one hp x⟩
  have hl : LipschitzWith K f := LipschitzWith.of_dist_le_mul fun x y => hf.dist_le_mul x y
  have ha : AntilipschitzWith J f :=
    AntilipschitzWith.of_le_mul_dist fun x y => hi.le_mul_dist x y
  obtain ⟨B,hB,hk,hj⟩ := embedding_equiv hl ha (H.leaf E)
  exact ⟨B,fun x => congrArg Subtype.val (hB x),
    (hB 1).trans (Subtype.ext one),hk,hj⟩

end QINilpotent.PaperI.Geometry
