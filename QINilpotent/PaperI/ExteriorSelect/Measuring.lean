module

public import QINilpotent.PaperI.ExteriorSelect.Dual

/-! The highest visible iterate and the terminal functional. The
first adjoint alone suffices to make the measurement descend. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set Module Filter Topology


namespace Exterior
open Mark Detection Scaling Loops
variable {M U : Type*} [LieRing M] [LieAlgebra ℝ M] [AddCommGroup U] [Module ℝ U]
    {I : LieIdeal ℝ M} (V : Piece I (second I) U) (p : Dual ℝ M)
    (kill : ∀ a ∈ fourth I, p a = 0)
    {n : ℕ} (A : Ordered.Diagonal (tensor V p) (Fin n))
variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {B : L →ₗ[ℝ] M}
    (b : FirstMap e B I) (hc : Central I)
    (image : ∀ a v, V.act B a v ∈ (tensor V p).first)
variable (X : L) (i : Fin n)

theorem R_iterate {z : M} (hz : z ∈ I) (k : ℕ) :
    (bracket M (B X) ^ k) z ∈ I := by
  induction k with
  | zero => rw [pow_zero]; exact hz
  | succ k ih =>
    rw [pow_succ',mul_apply_eq_comp,bracket_apply]; exact I.lie_mem ih

theorem V_iterate {z : M} (hz : z ∈ I) (k : ℕ) :
    V.p ((bracket M (B X) ^ k) z) = (V.act B X ^ k) (V.p z) := by
  induction k with
  | zero => rw [pow_zero,pow_zero]; rfl
  | succ k ih =>
    rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,← ih,V.act_proj _ _ _ (R_iterate _ hz _)]
    rfl

variable (B) in
structure Measurement where
  k : ℕ
  v : U
  φ : Dual ℝ M
  ℓ : Dual ℝ U
  coeff : ℝ
  pos : 1 ≤ k
  one : A.x i v = 1
  second : ∀ z ∈ Mark.second I, φ z = psi V p z v
  descend : ∀ z ∈ I, φ ⁅B X,z⁆ = ℓ (V.p z)
  terminal : ℓ.comp (V.act B X ^ k) = coeff • A.x i
  bottom : 2 ≤ k → ∃ z ∈ I, A.x i (V.p z) = 0 ∧
    (bracket M (B X) ^ k) z ∈ Mark.second I ∧ psi V p ((bracket M (B X) ^ k) z) = A.x i

include kill hc image

theorem measuring [LieModule.IsNilpotent M M] [FiniteDimensional ℝ U] :
    Nonempty (Measurement V p A B X i) := by
  let R := bracket M (B X)
  let N := I.toSubmodule ⊓ (A.x i).ker.comap V.p
  have nil : IsNilpotent R := LieModule.isNilpotent_toEnd_of_isNilpotent ℝ M M (B X)
  have he : A.x i (A.e i) = 1 := by rw [A.xe,ite_eq_left rfl]
  have ne : A.x i ≠ 0 := by intro h; rw [h,LinearMap.zero_apply] at he; exact zero_ne_one he
  obtain ⟨k,v,φ,hk,one,second,zero,last⟩ :=
    select N (Mark.second I).toSubmodule (psi V p) R (A.x i) nil ne
  let ℓ := (φ.comp R).comp V.s
  have descend (z : M) (hz : z ∈ I) : φ ⁅B X,z⁆ = ℓ (V.p z) := by
    refine (V.descend (φ.comp R) ?_ _ hz).symm
    intro w hw
    change φ ⁅B X,w⁆ = 0
    rw [second _ ((Mark.second I).lie_mem hw),no_second V p kill hc image _ hw,LinearMap.zero_apply]
  let row := ℓ.comp (V.act B X ^ k)
  have ker (w : U) (hw : A.x i w = 0) : row w = 0 := by
    have hh := zero (V.s w) ⟨V.mem w,show A.x i (V.p (V.s w)) = 0 by rwa [V.inv]⟩
    rw [pow_succ',mul_apply_eq_comp] at hh
    change φ ⁅B X,(bracket M (B X) ^ k) (V.s w)⁆ = 0 at hh
    rw [descend _ (R_iterate _ (V.mem _) _),V_iterate _ _ (V.mem _),V.inv] at hh
    exact hh
  refine ⟨k,v,φ,ℓ,row (A.e i),hk,one,second,descend,?_,?_⟩
  · ext w
    have hh := ker (w - A.x i w • A.e i) (by rw [map_sub,map_smul,he,smul_eq_mul,mul_one,sub_self])
    rw [map_sub,map_smul,sub_eq_zero,smul_eq_mul,mul_comm] at hh
    exact hh
  intro h
  obtain ⟨z,⟨hz,z₀⟩,h₁,h₂⟩ := last h
  exact ⟨z,hz,z₀,h₁,h₂⟩

end Exterior

end QINilpotent.PaperI
