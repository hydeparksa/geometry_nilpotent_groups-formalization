module

public import QINilpotent.PaperII.VectorModel.Odd

/-! The composition of two rotations with one common index is a matrix unit. Consequently a single non-zero vector generates the natural representation. -/
@[expose] public section
namespace QINilpotent.PaperII.OrthogonalModel
open Module Set LieAlgebra
open Matrix

variable {K I : Type*} [Field K] [DecidableEq I]
    {i j k l : I} {X Y Z : Matrix I I K}
attribute [local instance 100] LieRing.ofAssociativeRing
variable {a b : I → K} {s : Signs K I}

theorem E_action [Fintype I] (i j : I) (a : I → K) :
    E K i j *ᵥ a = a j • Pi.single i (1:K) := by
  funext k
  rw [E,Matrix.single_mulVec,Function.update_apply,Pi.smul_apply,Pi.single_apply]
  simp

namespace Signs
variable (s)

theorem tensor_unit (i j : I) :
    s.tensor (Pi.single i 1) (Pi.single j 1) = s.ε j • E K i j := by
  ext k l
  simp only [tensor_apply,Matrix.smul_apply,Pi.single_apply,E_apply,smul_eq_mul]
  split_ifs <;> simp <;> grind

theorem wedge_unit (i j : I) :
    s.wedge (Pi.single j 1) (Pi.single i 1) = s.ε j • s.rot i j := by
  rw [wedge,tensor_unit,tensor_unit,rot,smul_sub,smul_smul,σ,← mul_assoc,
    mul_comm (s.ε j) (s.ε i),mul_assoc,s.sq,mul_one]

variable [Fintype I]

theorem rotation_product (a : i ≠ j) (b : j ≠ k) (c : i ≠ k) :
    s.rot i j * s.rot j k = E K i k := by
  simp [rot,Matrix.sub_mul,Matrix.mul_sub,E_mul,a,b,c]

theorem rot_action (h : i ≠ j) : s.rot i j *ᵥ Pi.single j 1 = Pi.single i 1 := by
  rw [rot,Matrix.sub_mulVec,Matrix.smul_mulVec,E_action,E_action,Pi.single_eq_same,
    Pi.single_eq_of_ne h,zero_smul,smul_zero,sub_zero,one_smul]

theorem natural (d : 3 ≤ Fintype.card I) (N : Submodule K (I → K))
    (h : ∀ X ∈ s.skews, ∀ a ∈ N, X *ᵥ a ∈ N) (m : a ∈ N) (n : a ≠ 0) : N = ⊤ := by
  obtain ⟨i,f⟩ := Function.ne_iff.mp n
  let : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨j,b⟩ := exists_ne i
  obtain ⟨k,c,e⟩ := third b d
  have g : Pi.single k (1:K) ∈ N := by
    have q := h _ (s.rot_mem k j) _ (h _ (s.rot_mem j i) _ m)
    rw [Matrix.mulVec_mulVec,s.rotation_product c.symm b e.symm,E_action] at q
    exact (N.smul_mem_iff (show a i ≠ 0 from f)).mp q
  apply top_unique
  rw [← (Pi.basisFun K I).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨l,rfl⟩
  rw [Pi.basisFun_apply]
  by_cases t : l = k
  · rwa [t]
  have z := h _ (s.rot_mem l k) _ g
  rwa [s.rot_action t] at z

end Signs

end QINilpotent.PaperII.OrthogonalModel
