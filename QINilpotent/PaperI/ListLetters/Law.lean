module

public import QINilpotent.PaperI.ListDilation.Law
public import QINilpotent.PaperI.BoxFamily.Free

/-! Paper I §3, weighted lists. The exponents may be arbitrary positive
reals. No condition is imposed on the future images of the letters. -/
@[expose] public section
namespace QINilpotent.PaperI.Transfer
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Measure PaperII
open scoped CompactlySupported

open Geometry

variable {G L V ι : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {σ : DyadicLaw G} {w : ι → L} {a : ι → ℝ}
    {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ} {H : Stratified e D i c}

structure Letters (σ : DyadicLaw G) (e : ExpChart G L) (w : ι → L) (a : ι → ℝ) : Prop where
  positive : ∀ j, 0 < a j
  scale : ∀ n : ℤ, ∀ j, σ.linear e n (w j) = ((2^n : ℝ) ^ a j) • w j

omit [IsTopologicalGroup G] in
theorem Letters.exp (l : Letters σ e w a) (n : ℤ) (j : ι) (t : ℝ) :
    σ.act n (e.exp (t • w j)) = e.exp ((t * (2^n : ℝ) ^ a j) • w j) := by
  rw [← σ.linear_exp,map_smul,l.scale,mul_smul]

omit [IsTopologicalGroup G] in
theorem Letters.natural (l : Letters σ e w a) (n : ℕ) (j : ι) :
    σ.linear e n (w j) = ((2^n : ℝ) ^ a j) • w j := by
  rw [l.scale,zpow_natCast]

theorem length_add (n m : ℤ) (a : ℝ) :
    ((2 ^ (n + m) : ℝ) ^ a) = (2^n : ℝ) ^ a * (2^m : ℝ) ^ a := by
  rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),Real.mul_rpow (by positivity) (by positivity)]

theorem length_neg (n : ℕ) (a : ℝ) :
    ((2 ^ (-(n : ℤ)) : ℝ) ^ a) = ((2 : ℝ) ^ a)⁻¹ ^ n := by
  rw [zpow_neg,zpow_natCast,Real.inv_rpow (by positivity),← Real.rpow_natCast_mul
    (by norm_num : (0 : ℝ) ≤ 2),mul_comm,Real.rpow_mul_natCast (by norm_num),inv_pow]

variable (v : Basis ι ℝ V) (a : ι → ℝ)

noncomputable def diagonal (n : ℤ) : V →ₗ[ℝ] V :=
  v.constr ℝ fun j => ((2^n : ℝ) ^ a j) • v j

theorem diagonal_val (n : ℤ) (j : ι) : diagonal v a n (v j) = ((2^n : ℝ) ^ a j) • v j :=
  v.constr_basis ℝ _ _

theorem diagonal_zero : diagonal v a 0 = LinearMap.id := by
  apply v.ext
  intro j
  rw [diagonal_val,zpow_zero,Real.one_rpow,one_smul,LinearMap.id_apply]

theorem diagonal_add (n m : ℤ) :
    diagonal v a (n+m) = (diagonal v a n).comp (diagonal v a m) := by
  apply v.ext
  intro j
  rw [LinearMap.comp_apply,diagonal_val,diagonal_val,map_smul,diagonal_val,
    length_add,mul_comm _ ((2^m : ℝ)^a j),mul_smul]

variable [FiniteDimensional ℝ L]

noncomputable def weighted (U : Substitution H) (v : Basis ι ℝ V) (a : ι → ℝ) : DyadicLaw G where
  act n := U.act (diagonal v a n)
  cont n := U.cont _
  zero g := by rw [diagonal_zero,U.id]; rfl
  add n m g := by rw [diagonal_add,U.comp]; rfl

theorem weighted_letters (U : Substitution H) (v : Basis ι ℝ V) (a : ι → ℝ)
    (ha : ∀ j, 0 < a j) :
    Letters (weighted U v a) e (fun j => i (v j)) a := by
  refine ⟨ha,fun n j => ?_⟩
  apply e.exp.injective
  rw [DyadicLaw.linear_exp]
  change U.act (diagonal v a n) (H.horizontal.lift (v j)) = _
  rw [U.lift,diagonal_val]
  change e.exp (i _) = _
  rw [map_smul]

end QINilpotent.PaperI.Transfer
