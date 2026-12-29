module

public import QINilpotent.PaperII.ImageAdjoint.Equivariant

/-! No non-zero eigenvalue for an inner derivation on the image of a nilpotent algebra. -/
@[expose] public section
namespace QINilpotent.PaperII.Images
open Module Set
open Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne
open scoped Submodule
open SymbolLoss
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β δ κ : T →ₗ[ℝ] ℝ}
    {x y z : V} {A X : V →L[ℝ] V}
variable {W : Type*} [LieRing W] [LieAlgebra ℝ W] {f : V →ₗ[ℝ] W}

namespace Source

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ V] in
theorem no_eigen (b : Extends H f) (n : f x ≠ 0) {r : ℝ} (p : r ≠ 0)
    (q : ⁅f y,f x⁆ = r • f x) : False := by
  obtain ⟨F,u,v⟩ := b
  have a (t) : F (i t) = f t := LinearMap.congr_fun u t
  have grow (k : ℕ) : ∃ t ∈ stratum e i k, F t = f x := by
    induction k with
    | zero => exact ⟨i x,mem_first_stratum _ _ _,a x⟩
    | succ k h =>
      obtain ⟨t,m,w⟩ := h
      exact ⟨r⁻¹ • e.ad (i y) t,Submodule.smul_mem _ _ (mem_next_stratum y m),by
        rw [map_smul,v,w,a,q,inv_smul_smul₀ p]⟩
  obtain ⟨t,m,w⟩ := grow c
  rw [H.higher_zero le_rfl,Submodule.mem_bot] at m
  exact n (by rw [← w,m,map_zero])

end Source

end QINilpotent.PaperII.Images
