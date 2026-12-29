module

public import QINilpotent.PaperII.RealLayers.Words

/-! The simultaneous evaluations of the same Lie words on the model and on the real algebra form a subspace, a priori a linear relation. -/
@[expose] public section
namespace QINilpotent.PaperII.RealLayers
open Module Set LieAlgebra
open OrthogonalModel PeriodicModel

variable {L M : Type*} [LieRing L] [LieAlgebra ℝ L] [LieRing M] [LieAlgebra ℝ M]
    {D : Pair ℝ L} {P : Submodule ℝ L} {θ : D.P →ₗ[ℝ] M}
    {x y a b : L} {u v : M} {n m : ℕ}

noncomputable def joint (θ : D.P →ₗ[ℝ] M) (n : ℕ) := words (D.P.subtype.prod θ).range n

theorem joint_zero (θ : D.P →ₗ[ℝ] M) (x : D.P) : (x.val,θ x) ∈ joint θ 0 :=
  ⟨x,rfl⟩

theorem joint_bracket (h : (x,u) ∈ joint θ n) (k : (y,v) ∈ joint θ m) :
    (⁅x,y⁆,⁅u,v⁆) ∈ joint θ (n+m+1) := bracket h k

theorem first_image (θ : D.P →ₗ[ℝ] M) (n : ℕ) :
    (joint θ n).map (LinearMap.fst ℝ L M) = words D.P n := by
  change (joint θ n).map (LieHom.fst ℝ L M).toLinearMap = _
  rw [joint,map_words,← LinearMap.range_comp]
  change words D.P.subtype.range n = _
  rw [Submodule.range_subtype]

theorem second_image (θ : D.P →ₗ[ℝ] M) (n : ℕ) :
    (joint θ n).map (LinearMap.snd ℝ L M) = words θ.range n := by
  change (joint θ n).map (LieHom.snd ℝ L M).toLinearMap = _
  rw [joint,map_words,← LinearMap.range_comp]
  rfl

theorem first (h : (x,u) ∈ joint θ n) : x ∈ D.part ((n:ℤ)+1) := by
  apply words_part
  rw [← first_image θ]
  exact ⟨_,h,rfl⟩

theorem second (h : (x,u) ∈ joint θ n) : u ∈ words θ.range n := by
  rw [← second_image]
  exact ⟨_,h,rfl⟩

theorem second_lift (h : u ∈ words θ.range n) : ∃ x, (x,u) ∈ joint θ n := by
  rw [← second_image] at h
  obtain ⟨⟨x,v⟩,e,b⟩ := h
  change v = u at b
  exact ⟨x,b ▸ e⟩

def Respects (θ : D.P →ₗ[ℝ] M) :=
  ∀ n : ℕ, ∀ u, (0,u) ∈ joint θ n → u = 0

theorem Respects.unique (h : Respects θ) (p : (x,u) ∈ joint θ n) (q : (x,v) ∈ joint θ n) :
    u = v := by
  have g : (x-x,u-v) ∈ joint θ n := (joint θ n).sub_mem p q
  rw [sub_self] at g
  exact sub_eq_zero.mp (h n _ g)

end QINilpotent.PaperII.RealLayers
