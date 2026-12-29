module

public import QINilpotent.PaperII.MarkedPath.Bonds

/-! Project off two orthogonal neighbours. The sum of the two products is strictly less than four. -/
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

theorem Frame.outer (f : Frame M D μ x) (u : α ∈ nodes M D) (v : β ∈ nodes M D)
    (w : γ ∈ nodes M D) (m : β (sharp T α) < 0) (n : γ (sharp T α) < 0) (k : β ≠ γ) :
    γ (sharp T β) = 0 :=
  (nonpos f.toChamber w v k.symm).eq_of_not_lt (f.no_triangle u v w m n)

theorem incident (u : α ∈ nodes M D) (v : β ∈ nodes M D) (w : γ ∈ nodes M D)
    (o : γ (sharp T β) = 0) (m : Bond α β a b) (n : Bond α γ p q) :
    a*b + p*q < 4 := by
  let ξ := (2:ℝ) • α + (b:ℝ) • β + (q:ℝ) • γ
  have t : 0 < ξ D := by
    change 0 < 2 * α D + b * β D + q * γ D
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (mul_pos two_pos u.1.1)
      (mul_nonneg (Nat.cast_nonneg _) v.1.1.le)) (mul_nonneg (Nat.cast_nonneg _) w.1.1.le)
  have l := sharp_pos (show ξ ≠ 0 from fun e => t.ne' (by rw [e]; rfl))
  have g := ne_of_positive v.1
  have h := ne_of_positive w.1
  have z : ξ (sharp T β) = 0 := by
    simp only [ξ,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,o,m.flip.pair g,
      show β (sharp T β) = 2 * factor β by unfold factor; ring]
    ring
  have y : ξ (sharp T γ) = 0 := by
    simp only [ξ,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
      show β (sharp T γ) = 0 by rwa [sharp_symm],n.flip.pair h,
      show γ (sharp T γ) = 2 * factor γ by unfold factor; ring]
    ring
  have r : 0 < ξ (sharp T α) := by
    have e : sharp T ξ = (2:ℝ) • sharp T α + (b:ℝ) • sharp T β + (q:ℝ) • sharp T γ := by
      simp only [ξ,map_add,map_smul]
    rw [e] at l
    rw [map_add,map_add,map_smul,map_smul,map_smul,z,y,smul_zero,smul_zero,add_zero,add_zero,
      smul_eq_mul] at l
    exact pos_of_mul_pos_right l two_pos.le
  rw [evaluate (ne_of_positive u.1)] at r
  have s := pos_of_mul_pos_left r (factor_pos (ne_of_positive u.1)).le
  simp only [ξ,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,m.left,n.left,
    coroot_value (ne_of_positive u.1)] at s
  exact_mod_cast (show (a:ℝ)*b + p*q < 4 by linarith)

end QINilpotent.PaperII.Higher
