module

public import QINilpotent.PaperII.OrthogonalAdjoint.Both

/-! The subspace of words of length n+1 on a generating space. Numbering starts at zero as in the Carnot strata. -/
@[expose] public section
namespace QINilpotent.PaperII.RealLayers
open Module Set LieAlgebra
open OrthogonalModel PeriodicModel

variable {L M : Type*} [LieRing L] [LieAlgebra ℝ L] [LieRing M] [LieAlgebra ℝ M]
    {D : Pair ℝ L} {P : Submodule ℝ L} {θ : D.P →ₗ[ℝ] M}
    {x y a b : L} {u v : M} {n m : ℕ}

def words (P : Submodule ℝ L) : ℕ → Submodule ℝ L
  | 0 => P
  | n+1 => Submodule.span ℝ {z | ∃ x ∈ P, ∃ y ∈ words P n, ⁅x,y⁆ = z}

@[simp] theorem words_zero (P : Submodule ℝ L) : words P 0 = P := rfl

theorem step (h : x ∈ P) (k : y ∈ words P n) : ⁅x,y⁆ ∈ words P (n+1) :=
  Submodule.subset_span ⟨x,h,y,k,rfl⟩

theorem bracket (h : x ∈ words P n) (k : y ∈ words P m) : ⁅x,y⁆ ∈ words P (n+m+1) := by
  induction n generalizing x y m with
  | zero =>
    rw [zero_add]
    exact step h k
  | succ n ih =>
    rw [words] at h
    induction h using Submodule.span_induction with
    | mem z l =>
      obtain ⟨x,p,u,b,rfl⟩ := l
      rw [show n+1+m+1 = n+m+1+1 by omega,eq_sub_iff_add_eq.mpr (leibniz_lie x u y).symm]
      have l := ih b (step p k)
      rw [show n+(m+1)+1 = n+m+1+1 by omega] at l
      exact Submodule.sub_mem _ (step p (ih b k)) l
    | zero => rw [zero_lie]; exact Submodule.zero_mem _
    | add z a _ _ h g => rw [add_lie]; exact Submodule.add_mem _ h g
    | smul t z _ h => rw [smul_lie]; exact Submodule.smul_mem _ t h

theorem map_words (f : L →ₗ⁅ℝ⁆ M) (P : Submodule ℝ L) (n : ℕ) :
    (words P n).map f.toLinearMap = words (P.map f.toLinearMap) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [words,words,Submodule.map_span,← ih]
    congr 1
    ext z
    constructor
    · rintro ⟨_,⟨x,h,y,k,rfl⟩,rfl⟩
      exact ⟨_,⟨x,h,rfl⟩,_,⟨y,k,rfl⟩,(f.map_lie _ _).symm⟩
    rintro ⟨_,⟨x,h,rfl⟩,_,⟨y,k,rfl⟩,rfl⟩
    exact ⟨_,⟨x,h,y,k,rfl⟩,f.map_lie _ _⟩

theorem words_part (D : Pair ℝ L) (n : ℕ) : words D.P n ≤ D.part ((n:ℤ)+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [words,Nat.cast_succ,add_comm _ (1:ℤ)]
    apply Submodule.span_le.mpr
    rintro _ ⟨x,h,y,k,rfl⟩
    exact D.part_lie (by rwa [D.part_one]) (ih k)

theorem stable_words (f : End ℝ L) (s : ∀ x ∈ P, f x ∈ P) (n : ℕ)
    (t : ∀ x y, f ⁅x,y⁆ = ⁅f x,y⁆ + ⁅x,f y⁆) : ∀ x ∈ words P n, f x ∈ words P n := by
  induction n with
  | zero => exact s
  | succ n ih =>
    intro x h
    rw [words] at h
    induction h using Submodule.span_induction with
    | mem z l =>
      obtain ⟨x,p,y,b,rfl⟩ := l
      rw [t]
      exact Submodule.add_mem _ (step (s _ p) b) (step p (ih _ b))
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add z a _ _ h g => rw [map_add]; exact Submodule.add_mem _ h g
    | smul t z _ h => rw [map_smul]; exact Submodule.smul_mem _ t h

end QINilpotent.PaperII.RealLayers
