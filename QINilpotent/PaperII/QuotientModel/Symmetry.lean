module

public import QINilpotent.PaperII.QuotientModel.Descent

/-! Compact symmetries and derivations are determined on the generators. A scalar on the first layer occurs to its ordinary degree on every layer. -/
@[expose] public section
namespace QINilpotent.PaperII.RealLayers
open Module Set LieAlgebra
open Serre PeriodicModel
open LieAlgebra.SemiDirectSum

variable {L M : Type*} [LieRing L] [LieAlgebra ℝ L] [LieRing M] [LieAlgebra ℝ M]
    {D : Pair ℝ L} {P : Submodule ℝ L} {θ : D.P →ₗ[ℝ] M}
    {x y a b : L} {u v : M} {n m : ℕ}

theorem scale_joint (A : L →ₗ⁅ℝ⁆ L) (B : M →ₗ⁅ℝ⁆ M) (c : ℝ)
    (t : ∀ x : D.P, (c • A x.val,B (θ x)) ∈ joint θ 0)
    {p : L × M} (h : p ∈ joint θ n) : (c^(n+1) • A p.1,B p.2) ∈ joint θ n := by
  induction n generalizing p with
  | zero =>
    obtain ⟨x,rfl⟩ := h
    rw [pow_one]
    exact t x
  | succ n ih =>
    rw [joint,words] at h
    induction h using Submodule.span_induction with
    | mem p b =>
      obtain ⟨_,⟨x,rfl⟩,y,m,rfl⟩ := b
      have g := joint_bracket (t x) (ih m)
      rw [zero_add,smul_lie,lie_smul,smul_smul,← pow_succ',← A.map_lie,← B.map_lie] at g
      exact g
    | zero =>
      change (_ • A 0,B 0) ∈ _
      rw [map_zero,map_zero,smul_zero]
      exact Submodule.zero_mem _
    | add z a _ _ f g =>
      simp only [Prod.fst_add,Prod.snd_add,map_add,smul_add]
      exact Submodule.add_mem _ f g
    | smul a z _ f =>
      simp only [Prod.smul_fst,Prod.smul_snd,map_smul]
      rw [smul_comm]
      exact Submodule.smul_mem _ a f

namespace Comparison
variable (h : Comparison θ) (q : words θ.range n ≠ ⊥)

theorem derivation (b : a ∈ D.k) (F : LieDerivation ℝ M M)
    (t : ∀ x : D.P, θ ⟨⁅a,x.val⁆,D.kp b x.property⟩ = F (θ x))
    (x : D.part ((n:ℤ)+1)) :
    (h.equiv q ⟨⁅a,x.val⁆,D.k_part b x.property⟩).val = F (h.equiv q x).val :=
  h.respects.unique (h.applies q _) (propagate b F t (h.applies q x))

theorem symmetry (A : L →ₗ⁅ℝ⁆ L) (B : M →ₗ⁅ℝ⁆ M) (c : ℝ)
    (t : ∀ x : D.P, (c • A x.val,B (θ x)) ∈ joint θ 0) (x : D.part ((n:ℤ)+1)) :
    ∃ y : D.part ((n:ℤ)+1), y.val = c^(n+1) • A x.val ∧
      (h.equiv q y).val = B (h.equiv q x).val := by
  have g := scale_joint A B c t (h.applies q x)
  exact ⟨⟨_,first g⟩,rfl,h.respects.unique (h.applies q _) g⟩

end Comparison

end QINilpotent.PaperII.RealLayers
