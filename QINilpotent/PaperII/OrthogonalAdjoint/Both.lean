module

public import QINilpotent.PaperII.OrthogonalAdjoint.Simple

/-! Both real models have irreducible odd and even parts. For the vector model the even action is transported by padding. -/
@[expose] public section
namespace QINilpotent.PaperII.OrthogonalModel
open Module Set LieAlgebra
open Matrix

variable {I : Type*} [DecidableEq I] [Fintype I] {t i j k : I}
    {s : Signs ℝ I} {X Y : Matrix I I ℝ} {a u v : I → ℝ} {r : ℝ}
    {N : Submodule ℝ (Matrix I I ℝ)}
attribute [local instance 100] LieRing.ofAssociativeRing

open PeriodicModel

def SimpleEven {L : Type*} [LieRing L] [LieAlgebra ℝ L] (D : Pair ℝ L) : Prop :=
  ∀ N : Submodule ℝ L, N ≤ D.k →
    (∀ X ∈ D.k, ∀ Y ∈ N, ⁅X,Y⁆ ∈ N) → N ≠ ⊥ → D.k ≤ N

theorem simple_part {L : Type*} [LieRing L] [LieAlgebra ℝ L] {D : Pair ℝ L}
    (h : SimpleEven D) (n : ℤ) (N : Submodule ℝ L) (m : N ≤ D.part n)
    (b : ∀ X ∈ D.k, ∀ Y ∈ N, ⁅X,Y⁆ ∈ N) (z : N ≠ ⊥) : D.part n ≤ N := by
  by_cases a : Even n
  · rw [Pair.part,ite_eq_left a] at m ⊢
    exact h N m b z
  rw [Pair.part,ite_eq_right a] at m ⊢
  exact D.simple _ m b z

theorem Lorentz.symmetric (h : Lorentz s t) (d : 3 ≤ Fintype.card I) :
    SimpleEven (s.symmetric d) :=
  fun _ m b z => h.adjoint b d m z

theorem Lorentz.vector (h : Lorentz s t) (d : 3 ≤ Fintype.card I) :
    SimpleEven (s.vector d) := by
  intro N m b z
  change N ≤ s.skews.map pad at m
  change s.skews.map pad ≤ N
  apply Submodule.map_le_iff_le_comap.mpr
  apply h.adjoint _ d
  · intro X l
    obtain ⟨Y,g,e⟩ := m (show pad X ∈ N from l)
    rwa [← pad_injective e]
  · obtain ⟨u,n,x⟩ := (Submodule.ne_bot_iff _).mp z
    obtain ⟨X,_,rfl⟩ := m n
    exact (Submodule.ne_bot_iff _).mpr ⟨X,n,fun e => x (by rw [e,map_zero])⟩
  intro X e Y f
  change pad ⁅X,Y⁆ ∈ N
  exact (show pad ⁅X,Y⁆ = ⁅pad X,pad Y⁆ from embed.map_lie _ _) ▸ b _ ⟨X,e,rfl⟩ _ f

end QINilpotent.PaperII.OrthogonalModel
