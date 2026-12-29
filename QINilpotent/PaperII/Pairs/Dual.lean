module

public import QINilpotent.PaperII.Pairs.Peak

/-! Separate two distinct horizontal weights independently.
No third horizontal weight can vanish on their common kernel.
Indeed evaluation on the identity makes the relation affine, and
strict exposure would put all three points at the ends of a line. -/
@[expose] public section
namespace QINilpotent.PaperII.Pairs
open Module Filter Topology Set Metric Variation Adapted Homology Retract MatrixGroup Roots Orbit Centre CompactCase
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {n j : ℕ}
    {T : Submodule ℝ (V →L[ℝ] V)} {α β : T →ₗ[ℝ] ℝ}
    {γ δ σ τ : T →ₗ[ℝ] ℝ} {Y Z : T} {x y u v w : V} {z : L}
    {S R : Set (T →ₗ[ℝ] ℝ)} {E : Submodule ℝ V} {M U : Submodule ℝ L}

theorem dual (l : CompactCase.Lines H T) (a : α ∈ hWeights T) (b : β ∈ hWeights T)
    (n : α ≠ β) : ∃ X : T, α X = 1 ∧ β X = 0 := by
  obtain ⟨I,hi⟩ := identity l
  let d := α (sharp T α) - β (sharp T α)
  have pos : 0 < d := sub_pos.mpr (l.centre.strict l.irr a b n.symm)
  refine ⟨d⁻¹ • (sharp T α - β (sharp T α) • I),?_,?_⟩
  · rw [map_smul,map_sub,map_smul,hi _ a,smul_eq_mul,smul_eq_mul,mul_one]
    exact inv_mul_cancel₀ pos.ne'
  · rw [map_smul,map_sub,map_smul,hi _ b,smul_eq_mul,smul_eq_mul,mul_one,sub_self,mul_zero]

theorem third (l : CompactCase.Lines H T) (a : α ∈ hWeights T) (b : β ∈ hWeights T)
    (n : α ≠ β) (g : γ ∈ hWeights T) (na : γ ≠ α) (nb : γ ≠ β) :
    ∃ Z : T, α Z = 0 ∧ β Z = 0 ∧ γ Z ≠ 0 := by
  obtain ⟨X,hx,kx⟩ := dual l a b n
  obtain ⟨Y,hy,ky⟩ := dual l b a n.symm
  by_contra! h
  have eq (Z : T) : γ Z = α Z * γ X + β Z * γ Y := by
    have d := h (Z - α Z • X - β Z • Y) (by simp [hx,ky]) (by simp [hy,kx])
    rw [map_sub,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at d
    linarith
  obtain ⟨I,hi⟩ := identity l
  have id := eq I
  rw [hi _ g,hi _ a,hi _ b,one_mul,one_mul] at id
  have yp : 0 < γ Y := by
    apply pos_of_mul_pos_right _ (sub_pos.mpr (l.centre.strict l.irr a b n.symm)).le
    nlinarith only [eq (sharp T α),congrArg (α (sharp T α) * ·) id,l.centre.strict l.irr a g na]
  have xp : 0 < γ X := by
    apply pos_of_mul_pos_right _ (sub_pos.mpr (l.centre.strict l.irr b a n)).le
    nlinarith only [eq (sharp T β),congrArg (β (sharp T β) * ·) id,l.centre.strict l.irr b g nb]
  have s := add_lt_add (mul_lt_mul_of_pos_right (l.centre.strict l.irr g a na.symm) xp)
    (mul_lt_mul_of_pos_right (l.centre.strict l.irr g b nb.symm) yp)
  rw [← eq,← mul_add,← id,mul_one] at s
  exact lt_irrefl _ s

end QINilpotent.PaperII.Pairs
