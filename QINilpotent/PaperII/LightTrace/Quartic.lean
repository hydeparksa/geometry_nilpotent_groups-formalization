module

public import QINilpotent.PaperII.LightTrace.QuarticEntries

/-! Detection in every step for the quartic string by the two rows of the table in §14. -/
@[expose] public section
namespace QINilpotent.PaperII.LightFrame
open Module Set LieAlgebra
open Matrix OrthogonalModel RankOne
open scoped RealInnerProductSpace

variable {I U : Type*} [DecidableEq I] [Fintype I] [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] {s : Signs ℝ I} {t i j : I}
    {X Y : Matrix I I ℝ} {a b : I → ℝ} {u v w : U} {r : ℝ}
attribute [local instance 100] LieRing.ofAssociativeRing
namespace Plane
variable (p : Plane s t i U)
variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {e : ExpChart G L} {i₀ : V →ₗ[ℝ] L} {D : Dilations G} {c m : ℕ}
    {H : Stratified e D i₀ c} [FiniteDimensional ℝ L]

theorem quartic_even (B : Tower H (s.symmetric p.dimension) m) (a : Even (m:ℤ)) (e : ‖u‖ = 1) :
    B.Detects (p.quartic.R u) := by
  intro Q sym q
  have eq : (s.symmetric p.dimension).part ((m:ℤ)+1) = s.traceless := by
    rw [PeriodicModel.Pair.part,ite_eq_right (by rw [Int.even_add]; simp only [a]; norm_num)]
    rfl
  have z : p.sym (-1) u ∈ (s.symmetric p.dimension).part ((m:ℤ)+1) := eq.symm ▸ p.sym_mem _ _
  have w : p.centred u ∈ (s.symmetric p.dimension).part ((m:ℤ)+1) := eq.symm ▸ p.centred_mem e
  exact B.quartic_witness Q sym p.quartic.highest (b := p.sym 1 u) (p.sym_mem _ _) z w
    (p.sym_top u) (p.centred_top u)
    (Tower.nonzero_pair q (p.mixed_bottom u) (p.mixed_centred e) (by norm_num) one_ne_zero)

theorem quartic_odd (B : Tower H (s.symmetric p.dimension) m) (a : ¬ Even (m:ℤ)) (e : ‖u‖ = 1) :
    B.Detects p.quartic.p := by
  intro Q sym q
  have eq : (s.symmetric p.dimension).part ((m:ℤ)+1) = s.skews := by
    rw [PeriodicModel.Pair.part,ite_eq_left (by rw [Int.even_add]; simp only [a]; norm_num)]
    rfl
  have z : height s t i ∈ (s.symmetric p.dimension).part ((m:ℤ)+1) := eq.symm ▸ ht_mem _ _ _
  have w : p.R u ∈ (s.symmetric p.dimension).part ((m:ℤ)+1) := eq.symm ▸ p.high u
  have k : ⁅p.quartic.p,p.R u⁆ = 0 := by
    rw [← lie_skew p.quartic.p]
    exact neg_eq_zero.mpr (p.quartic.kill _)
  exact B.quartic_witness Q sym p.quartic.highest (b := p.sym 1 u) (p.sym_mem _ _) z w
    (p.sym_top u) k (Tower.nonzero_pair q p.top_height (p.mixed_raise e) (by norm_num) (by norm_num))

end Plane

end QINilpotent.PaperII.LightFrame
