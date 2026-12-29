module

public import QINilpotent.PaperII.Diagram.Conclusion

/-! Cartan integers along an edge. Strictness of the product
bound follows by projecting off the second root. -/
@[expose] public section
namespace QINilpotent.PaperII.Edge
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}

theorem evaluate (a : α ≠ 0) (β : T →ₗ[ℝ] ℝ) :
    β (sharp T α) = β (coroot α) * factor α := by
  rw [coroot,map_smul,smul_eq_mul,mul_comm (factor α)⁻¹,mul_assoc,
    inv_mul_cancel₀ (factor_pos a).ne',mul_one]

theorem negative (a : α ≠ 0) (d : β (sharp T α) < 0) : 0 < -β (coroot α) := by
  rw [evaluate a β] at d
  exact neg_pos.mpr (neg_of_mul_neg_left d (factor_pos a).le)

theorem integer (c : Chamber G D) (a : α ∈ positive G D) (b : β ∈ positive G D)
    (d : β (sharp T α) < 0) : ∃ n : ℕ, -β (coroot α) = n ∧ 0 < n := by
  obtain ⟨j,e⟩ := cartan c a b.2
  rw [LinearMap.neg_apply] at e
  have p := negative (ne_of_positive a) d
  rw [e] at p ⊢
  have q : 0 < j := by exact_mod_cast p
  exact ⟨j.toNat,by rw [← Int.cast_natCast,Int.toNat_of_nonneg q.le],by omega⟩

theorem strict (a : α ∈ positive G D) (b : β ∈ positive G D) (d : α (sharp T β) < 0) :
    -α (coroot β) * -β (coroot α) < 4 := by
  have na := ne_of_positive a
  have nb := ne_of_positive b
  let r := -α (coroot β)
  let γ := (2 : ℝ) • α + r • β
  have p : 0 < r := negative nb d
  have n : γ ≠ 0 := by
    have m : 0 < γ D := by
      change 0 < 2 * α D + r * β D
      exact add_pos (mul_pos zero_lt_two a.1) (mul_pos p b.1)
    exact fun e => m.ne (by rw [e,LinearMap.zero_apply])
  have z : γ (sharp T β) = 0 := by
    rw [evaluate nb]
    change (2 * α (coroot β) + r * β (coroot β)) * factor β = 0
    rw [coroot_value nb]
    unfold r
    ring
  have t := sharp_pos n
  rw [show sharp T γ = (2 : ℝ) • sharp T α + r • sharp T β by
    unfold γ; rw [map_add,map_smul,map_smul],
    map_add,map_smul,map_smul,z,smul_zero,add_zero,smul_eq_mul,evaluate na,LinearMap.add_apply,
    LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,coroot_value na] at t
  have v := pos_of_mul_pos_right t (by norm_num)
  have w := pos_of_mul_pos_left v (factor_pos na).le
  unfold r at w
  linarith

end QINilpotent.PaperII.Edge
