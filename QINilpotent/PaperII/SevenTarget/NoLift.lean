module

public import QINilpotent.PaperII.SevenMatrix.Cycle

/-! The matrix family cannot be the restriction of a homomorphism from a stratified nilpotent algebra. -/
@[expose] public section
namespace QINilpotent.PaperII.Seven
open Module Set
open Images
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
open Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne
open scoped Submodule
open SymbolLoss

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {S₀ : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : S₀} {μ ν α β δ κ : S₀ →ₗ[ℝ] ℝ}
    {x y z : V} {A X : V →L[ℝ] V}
variable {f : V →ₗ[ℝ] U} {s : Source (fullGroup H.horizontal) Y μ x rules}
    (h : Intertwines s.peak peak f)

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ V] in
theorem no_lift {g : V →ₗ[ℝ] W} (a : g x = T top) (b : g y = T centre)
    (u : Extends H g) : False := by
  obtain ⟨P,t,r⟩ := u
  have v (z) : P (i z) = g z := LinearMap.congr_fun t z
  have grow (n : ℕ) : ∃ z ∈ stratum e i (n*3), P z = T top := by
    induction n with
    | zero => exact ⟨i x,mem_first_stratum _ _ _,(v x).trans a⟩
    | succ n ih =>
      obtain ⟨z,k,m⟩ := ih
      rw [Nat.succ_mul]
      refine ⟨(-64:ℝ)⁻¹ • e.ad (i y) (e.ad (i y) (e.ad (i y) z)),Submodule.smul_mem _ _
        (mem_next_stratum y (mem_next_stratum y (mem_next_stratum y k))),?_⟩
      rw [map_smul,r,r,r,v,m,b,cycle,inv_smul_smul₀ (by norm_num : (-64:ℝ) ≠ 0)]
  obtain ⟨z,k,m⟩ := grow c
  rw [H.higher_zero (by omega : c ≤ c*3),Submodule.mem_bot] at k
  exact nonzero (by rw [← m,k,map_zero])

include h in
theorem forbidden (u : Extends H (T.comp f)) : False := by
  obtain ⟨y,b⟩ := h.surjective spans centre
  exact no_lift (x := x) (y := y) (congrArg T h.top) (congrArg T b) u

end QINilpotent.PaperII.Seven
