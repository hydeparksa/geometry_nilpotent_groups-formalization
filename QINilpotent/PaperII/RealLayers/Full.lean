module

public import QINilpotent.PaperII.RealLayers.Stable

/-! At every surviving degree the scalar extension test and irreducibility force the simultaneous graph to project bijectively to each side. -/
@[expose] public section
namespace QINilpotent.PaperII.RealLayers
open Module Set LieAlgebra
open OrthogonalModel PeriodicModel

variable {L M : Type*} [LieRing L] [LieAlgebra ℝ L] [LieRing M] [LieAlgebra ℝ M]
    {D : Pair ℝ L} {P : Submodule ℝ L} {θ : D.P →ₗ[ℝ] M}
    {x y a b : L} {u v : M} {n m : ℕ}

structure Comparison (θ : D.P →ₗ[ℝ] M) : Prop where
  respects : Respects θ
  compatible : Compatible θ
  simple : SimpleEven D

namespace Comparison
variable (h : Comparison θ) (q : words θ.range n ≠ ⊥)
include h q

theorem some_word : ∃ x u, (x,u) ∈ joint θ n ∧ x ≠ 0 ∧ u ≠ 0 := by
  obtain ⟨u,b,e⟩ := (Submodule.ne_bot_iff _).mp q
  obtain ⟨x,p⟩ := second_lift b
  exact ⟨x,u,p,fun t => e (h.respects n u (by rwa [← t])),e⟩

theorem full : D.part ((n:ℤ)+1) ≤ words D.P n := by
  apply simple_part h.simple _ _ (words_part D n) (fun _ m _ b => domain_stable h.compatible m b)
  obtain ⟨x,u,p,b,_⟩ := h.some_word q
  rw [← first_image θ]
  exact (Submodule.ne_bot_iff _).mpr ⟨x,⟨_,p,rfl⟩,b⟩

theorem exists_image (b : x ∈ D.part ((n:ℤ)+1)) : ∃ u, (x,u) ∈ joint θ n := by
  have t := h.full q b
  rw [← first_image θ] at t
  obtain ⟨⟨y,u⟩,p,e⟩ := t
  change y = x at e
  exact ⟨u,e ▸ p⟩

theorem kernel (b : (x,(0:M)) ∈ joint θ n) : x = 0 := by
  by_contra v
  have z : nulls θ n ≠ ⊥ := (Submodule.ne_bot_iff _).mpr ⟨x,b,v⟩
  have g : nulls θ n ≤ D.part ((n:ℤ)+1) :=
    fun a p => first (show (a,(0:M)) ∈ joint θ n from p)
  have f := simple_part h.simple _ _ g (fun _ m _ l => nulls_stable h.compatible m l) z
  obtain ⟨y,u,p,_,e⟩ := h.some_word q
  exact e (h.respects.unique p (f (first p)))

end Comparison

end QINilpotent.PaperII.RealLayers
