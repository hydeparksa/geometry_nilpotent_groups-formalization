module

public import QINilpotent.PaperII.Strings.Pairing
public import QINilpotent.PaperII.Span.Activity

/-! Use the negative root space itself as parameter space.
Its Euclidean product is the indicated multiple of the trace form. -/
@[expose] public section
namespace QINilpotent.PaperII.Strings
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}

noncomputable def factor (α : T →ₗ[ℝ] ℝ) : ℝ := α (sharp T α) / 2

noncomputable def coroot (α : T →ₗ[ℝ] ℝ) : T := (factor α)⁻¹ • sharp T α

noncomputable def dot (α : T →ₗ[ℝ] ℝ) :
    (V →L[ℝ] V) →ₗ[ℝ] (V →L[ℝ] V) →ₗ[ℝ] ℝ := factor α • frob

theorem ne_of_positive (h : α ∈ positive G D) : α ≠ 0 :=
  fun e => h.1.ne (by rw [e,LinearMap.zero_apply])

theorem factor_pos (h : α ≠ 0) : 0 < factor α := half_pos (sharp_pos h)

theorem coroot_value (h : α ≠ 0) : α (coroot α) = 2 := by
  rw [coroot,map_smul,smul_eq_mul]
  rw [← div_eq_inv_mul,div_eq_iff (factor_pos h).ne']
  unfold factor
  ring

theorem dot_apply (α : T →ₗ[ℝ] ℝ) (X Y : V →L[ℝ] V) :
    dot α X Y = factor α * frob X Y := rfl

theorem dot_symm (α : T →ₗ[ℝ] ℝ) (X Y : V →L[ℝ] V) : dot α X Y = dot α Y X := by
  rw [dot_apply,dot_apply,frob_symm]

theorem dot_pos (h : α ≠ 0) (n : X ≠ 0) : 0 < dot α X X :=
  mul_pos (factor_pos h) (frob_pos n)

@[instance_reducible] noncomputable def parameterCore (G : Subgroup (V ≃ₗ[ℝ] V)) (h : α ≠ 0) :
    InnerProductSpace.Core ℝ (rootSpace G T (-α)) where
  inner X Y := dot α X.val Y.val
  conj_inner_symm X Y := dot_symm α Y.val X.val
  re_inner_nonneg X := le_of_not_gt fun g =>
    (mul_nonneg (factor_pos h).le (frob_nonneg X.val)).not_gt g
  add_left X Y Z := by
    change dot α (X.val + Y.val) Z.val = _
    rw [map_add,LinearMap.add_apply]
  smul_left X Y r := by
    change dot α (r • X.val) Y.val = r * dot α X.val Y.val
    rw [map_smul,LinearMap.smul_apply,smul_eq_mul]
  definite X f := Subtype.ext (by
    by_contra n
    exact (dot_pos h n).ne' f)

def UnitLowering (G : Subgroup (V ≃ₗ[ℝ] V)) (α : T →ₗ[ℝ] ℝ) (X : V →L[ℝ] V) :=
  X ∈ rootSpace G T (-α) ∧ dot α X X = 1

theorem UnitLowering.ne (u : UnitLowering G α X) : X ≠ 0 := by
  intro e
  have h := u.2
  rw [e,map_zero] at h
  exact zero_ne_one h

theorem normalise (h : α ≠ 0) (a : X ∈ rootSpace G T (-α)) (n : X ≠ 0) :
    UnitLowering G α ((Real.sqrt (dot α X X))⁻¹ • X) := by
  refine ⟨Submodule.smul_mem _ _ a,?_⟩
  have p := dot_pos h n
  rw [map_smul (dot α),LinearMap.smul_apply,map_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,← pow_two,
    inv_pow,Real.sq_sqrt p.le,inv_mul_cancel₀ p.ne']

theorem unit_exists (h : α ∈ positive G D) : ∃ X, UnitLowering G α X := by
  obtain ⟨X,a,n⟩ := mem_adjointWeights.mp h.2
  exact ⟨_,normalise (ne_of_positive h) a n⟩

end QINilpotent.PaperII.Strings
