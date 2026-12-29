module

public import QINilpotent.PaperII.NeutralGroup.Variation

/-! Maximise the sum of column pairings over a compact family
of connected neutral rotations. Testing at the maximiser gives
a critical residual map for all available directions. -/
@[expose] public section
namespace QINilpotent.PaperII.DoubleWall
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open NormedSpace
open Edge
open Rotations
open WallLine

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}
    {J I S : Set (T →ₗ[ℝ] ℝ)} {H : T}
    {P Q : Submodule ℝ (V →L[ℝ] V)}
variable (c : ClosedGroup G) (n : β ≠ 0)
    {R : Module.End ℝ (rootSpace G T (-β))}
    {P₀ : Submodule ℝ (Module.End ℝ (rootSpace G T (-β)))}

theorem fit (S : Set (V →L[ℝ] V)) (k : IsCompact S) (i : (1 : V →L[ℝ] V) ∈ S)
    (j : S ⊆ connected G T) (r : (parameterFrame G n).Orthogonal R)
    (v : ∀ L ∈ P₀, ∃ B : skewCentraliser G T, onRoot c β B = L ∧
      ∀ A ∈ S, ∀ t : ℝ, A * flow B.val t ∈ S) :
    ∃ A, ∃ a : A ∈ S, (parameterFrame G n).Critical
      (action c (connected_adj (j a)) β * R) P₀ := by
  let e := (parameterFrame G n).e
  let F (A : V →L[ℝ] V) := ∑ l, frob (R (e l)).val (rot A (e l).val)
  have f : Continuous F := continuous_finsetSum _ fun l _ =>
    (frob (R (e l)).val).continuous_of_finiteDimensional.comp (rot_cont _)
  obtain ⟨A,a,m⟩ := k.exists_isMaxOn ⟨1,i⟩ f.continuousOn
  let W := action c (connected_adj (j a)) β * R
  let x l := (W (e l)).val
  let y l := (e l).val
  have t (B : skewCentraliser G T) (b : ∀ A ∈ S, ∀ s : ℝ, A * flow B.val s ∈ S) :
      ∀ s, ∑ l, frob (x l) (turn B.val (y l) s) ≤ ∑ l, frob (x l) (y l) := by
    intro s
    have q := (connected_mem (j a)).1
    have eq (l) (Z : V →L[ℝ] V) : frob (x l) Z = frob (R (e l)).val (rot A Z) := by
      rw [← rot_isometry q (x l)]
      unfold x W
      rw [mul_apply_eq_comp,action_apply,cancel_rot q]
    have w : F (A * flow B.val s) ≤ F A := m (b A a s)
    simpa only [F,rot_mul,rot_flow (c.skew_iff.mp B.property.2).2,eq,y] using w
  refine ⟨A,a,(action_orthogonal c (connected_adj (j a)) n).mul r,?_,?_⟩
  · intro L h
    obtain ⟨B,rfl,b⟩ := v L h
    have g := (column_variation (c.skew_iff.mp B.property.2).2 x y (t B b)).1
    change ∑ l, dot β (x l) (br B.val (y l)) = 0
    simp only [dot_apply,← Finset.mul_sum,g,mul_zero]
  · intro L h
    obtain ⟨B,rfl,b⟩ := v L h
    have g := (column_variation (c.skew_iff.mp B.property.2).2 x y (t B b)).2
    change 0 ≤ ∑ l, dot β (br B.val (x l)) (br B.val (y l))
    simp only [dot_apply,← Finset.mul_sum]
    exact mul_nonneg (factor_pos n).le g

end QINilpotent.PaperII.DoubleWall
