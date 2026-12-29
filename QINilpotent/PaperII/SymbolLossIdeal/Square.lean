module

public import QINilpotent.PaperII.SymbolLossSpectral.Select

/-! The contraction by a covector has square zero. We record low-degree identities with the signs of the Chevalley–Eilenberg boundary. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolLoss
open SymbolTest
open Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped RealInnerProductSpace InnerProduct ContDiff

universe uv
variable {G L : Type*} {V : Type uv} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β δ κ : T →ₗ[ℝ] ℝ}
    {n j k r q : ℕ} {u v : V} {x y : L} {C : Chain L n} {B : Chain L (n+1)}
    {b₁ : V ≃ₗ[ℝ] V} {A₁ : L →L[ℝ] L}
variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {r s : M} {w : M →ₗ[ℝ] ℂ} {S : Submodule ℂ (M →ₗ[ℝ] ℂ)}
    {R : Cohomology H 1 q M} {d : Line Y μ}
    {X U : V →L[ℝ] V} {B₂ : Chain L 2}
    {C₁ : Chain L 1} {C₃ : Chain L 3}
    {ξ : L →L[ℝ] ℝ}

omit [FiniteDimensional ℝ L] in
theorem negative (B : Chain L n) : -B = (-1:ℝ) • B := by
  apply ContinuousLinearMap.ext
  intro a
  change -(B a) = (-1:ℝ) * B a
  rw [neg_one_mul]

omit [FiniteDimensional ℝ L] in
theorem difference (B C : Chain L n) : B - C = B + (-1:ℝ) • C := by
  apply ContinuousLinearMap.ext
  intro a
  change B a - C a = B a + (-1:ℝ) * C a
  rw [neg_one_mul,sub_eq_add_neg]

omit [FiniteDimensional ℝ L] in
theorem cancellation (B : Chain L n) : B + (-1:ℝ) • B = 0 := by
  apply ContinuousLinearMap.ext
  intro a
  change B a + (-1:ℝ) * B a = 0
  rw [neg_one_mul,add_neg_cancel]

theorem cap_zero (ξ : L →L[ℝ] ℝ) (x : L) (C : Chain L 0) :
    cap ξ 0 (insertAt 0 x C) = ξ x • C := by
  apply ContinuousLinearMap.ext
  intro a
  rw [cap_apply,insert_apply,smul_apply,← map_smul]
  congr 1
  apply ContinuousAlternatingMap.ext
  intro v
  rw [ContinuousAlternatingMap.curryLeft_apply_apply,Forms.wedge_apply,Fin.sum_univ_one,
    smul_apply,Fin.val_zero,pow_zero,one_smul,Matrix.cons_val_zero]
  congr 2

theorem cap_twice (ξ : L →L[ℝ] ℝ) (B : Chain L (n+2)) :
    cap ξ n (cap ξ (n+1) B) = 0 := by
  induction n with
  | zero =>
    suffices (⊤ : Submodule ℝ (Chain L 2)) ≤ ((cap ξ 0).comp (cap ξ 1)).ker from
      this Submodule.mem_top
    rw [← part_top]
    refine part_step ?_
    intro x _ C _
    rw [LinearMap.mem_ker,LinearMap.comp_apply,cap_insert,difference,map_add,map_smul,
      map_smul,cap_zero,cancellation]
  | succ n ih =>
    suffices (⊤ : Submodule ℝ (Chain L (n+3))) ≤
        ((cap ξ (n+1)).comp (cap ξ (n+2))).ker from this Submodule.mem_top
    rw [← part_top]
    refine part_step ?_
    intro x _ C _
    rw [LinearMap.mem_ker,LinearMap.comp_apply,cap_insert,difference,map_add,map_smul,
      map_smul,cap_insert,ih,map_zero,difference,smul_zero,add_zero,cancellation]

omit [FiniteDimensional ℝ V] in
theorem point_cycle (H : Stratified e D i c) (C : Chain L 1) : Cycle e C := by
  intro a
  rw [ce_scalar H,map_zero]

end SymbolLoss

end QINilpotent.PaperII
