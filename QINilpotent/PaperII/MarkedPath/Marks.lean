module

public import QINilpotent.PaperII.FaceBound.Consequences

/-! The case of a single marked vertex. Record the normalisation against its sharp vector. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne LastLowering
open scoped Submodule

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B X Y Z : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {D : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {u v w : U} {k n : ℕ}
    {γ δ ξ η : T →ₗ[ℝ] ℝ} {S J I : Set (T →ₗ[ℝ] ℝ)}
    {E F : Submodule ℝ V} {H : T} {r : ℝ}
    {b : ℕ}
    {ι κ : Type*} {j l k₀ : ι}
    {ρ ψ τ ζ : T →ₗ[ℝ] ℝ} {a b₀ p q : ℕ}

structure Sole (M : Subgroup (V ≃ₗ[ℝ] V)) (D : T) (μ α : T →ₗ[ℝ] ℝ) extends Generated M D μ where
  node : α ∈ nodes M D
  marked : α ∈ active M D μ
  value : μ (coroot α) = 1
  unique : ∀ β ∈ nodes M D, β ∈ active M D μ → β = α

namespace Sole
variable (s : Sole M D μ α)
include s

theorem ne : α ≠ 0 := ne_of_positive s.node.1

theorem pos : 0 < factor α := factor_pos s.ne

theorem cost : μ (sharp T α) = factor α := by rw [evaluate s.ne,s.value,one_mul]

theorem other (b : β ∈ nodes M D) (n : β ≠ α) : μ (sharp T β) = 0 :=
  (s.nonneg s.highest b.1).eq_of_not_lt (fun v => n (s.unique _ b ⟨b.1,v⟩)) |>.symm

theorem inactive (b : β ∈ nodes M D) (n : β ≠ α) : μ (coroot β) = 0 := by
  have t := s.other b n
  have g := ne_of_positive b.1
  rw [evaluate g] at t
  exact (mul_eq_zero.mp t).resolve_right (factor_pos g).ne'

end Sole

omit [FiniteDimensional ℝ V] in
theorem insert_full (m : Wall.Full J ξ) (β : T →ₗ[ℝ] ℝ) :
    Wall.Full (insert β J) (ξ+β) := by
  have l := AddSubmonoid.closure_mono (subset_insert β J)
  have k := AddSubmonoid.subset_closure (mem_insert β J)
  refine ⟨add_mem (l m.mem) k,?_⟩
  rintro γ (e|g)
  · subst γ
    exact ⟨_,l m.mem,add_comm _ _⟩
  obtain ⟨ν,h,rfl⟩ := m.contains _ g
  exact ⟨_,add_mem (l h) k,add_assoc _ _ _⟩

end QINilpotent.PaperII.Higher
