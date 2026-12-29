module

public import QINilpotent.PaperII.LightTrace.VectorEntries

/-! Detection in every step for the vector string. The coroot and the transverse vector exchange places when the parity changes. -/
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

theorem vector_even (B : Tower H (s.vector p.dimension) m) (a : Even (m:ℤ)) (u : U) :
    B.Detects (p.vector.R u) := by
  intro Q sym q
  have hw : pad (height s t i) ∈ (s.vector p.dimension).part m := by
    rw [PeriodicModel.Pair.part,ite_eq_left a]
    exact ⟨_,ht_mem s t i,rfl⟩
  have hz : s.block (p.E u) ∈ (s.vector p.dimension).part ((m:ℤ)+1) := by
    rw [PeriodicModel.Pair.part,ite_eq_right (by rw [Int.even_add]; simp only [a]; norm_num)]
    exact ⟨_,rfl⟩
  refine B.vector_witness Q sym p.vector.highest (b := s.block (p.E u)) ⟨_,rfl⟩ hw hz
    (p.first_double u) ?_ (p.on_transverse u) ?_
  · rw [p.on_highest,lie_smul,lie_self,smul_zero]
  exact Tower.nonzero_pair q (p.first_bracket u) (p.after_height u) (by norm_num) (by norm_num)

theorem vector_odd (B : Tower H (s.vector p.dimension) m) (a : ¬ Even (m:ℤ)) (e : ‖u‖ = 1) :
    B.Detects p.vector.p := by
  intro Q sym q
  have hw : s.block (p.E u) ∈ (s.vector p.dimension).part m := by
    rw [PeriodicModel.Pair.part,ite_eq_right a]
    exact ⟨_,rfl⟩
  have hz : pad (height s t i) ∈ (s.vector p.dimension).part ((m:ℤ)+1) := by
    rw [PeriodicModel.Pair.part,ite_eq_left (by rw [Int.even_add]; simp only [a]; norm_num)]
    exact ⟨_,ht_mem s t i,rfl⟩
  exact B.vector_witness Q sym p.vector.highest (b := s.block (p.E u)) ⟨_,rfl⟩ hw hz
    (p.first_double u) (p.first_double u) (lie_self _)
    (Tower.nonzero_pair q p.on_highest (p.after_transverse e) (by norm_num) (by norm_num))

end Plane

end QINilpotent.PaperII.LightFrame
