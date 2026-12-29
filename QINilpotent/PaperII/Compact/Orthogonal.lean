module

public import QINilpotent.PaperII.Compact.Central
public import QINilpotent.PaperII.Two.Distance
public import QINilpotent.PaperII.Two.Powers

/-! In orthonormal coordinates a scalar times an orthogonal matrix
satisfies a global quadratic estimate from its trace and volume. -/
@[expose] public section
namespace QINilpotent.PaperII.CompactCase
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots Orbit Centre
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {ι : Type*} [Fintype ι] {s : ℝ} {d : ℕ}
open Energy Two

omit [FiniteDimensional ℝ V] in
theorem column_eq (v : OrthonormalBasis ι ℝ V) (x : V) :
    column v.toBasis x = ‖x‖^2 := by
  simpa only [column,Basis.coord_apply,v.coe_toBasis_repr_apply,v.repr_apply_apply,
    Real.norm_eq_abs,sq_abs] using v.sum_sq_norm_inner_right x

theorem scalar_distance (v : OrthonormalBasis ι ℝ V) (hb : b ∈ K G)
    (h : ∀ x, a x = s • b x) :
    ‖normalPart v.toBasis ⊥ (operator a - 1)‖^2 =
      (finrank ℝ V:ℝ)*s^2 + finrank ℝ V - 2*tr (operator a) := by
  have t := (mem_K.mp (mem_operators.mpr hb)).2
  have d (j : ι) : column v.toBasis (a (v.toBasis j)) = s^2 := by
    rw [column_eq,h,norm_smul,Real.norm_eq_abs,
      show ‖b (v.toBasis j)‖ = _ from orthogonal_norm t _,v.coe_toBasis,v.norm_eq_one,mul_one,sq_abs]
  rw [Two.distance,finrank_eq_card_basis v.toBasis]
  simp only [d,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rfl

theorem scalar_trace (hb : b ∈ K G) (hs : 0 ≤ s) (h : ∀ x, a x = s • b x) :
    tr (operator a) ≤ (finrank ℝ V:ℝ)*s := by
  let v := stdOrthonormalBasis ℝ V
  have t := (mem_K.mp (mem_operators.mpr hb)).2
  rw [tr_sum v]
  refine le_trans (Finset.sum_le_sum (g := fun _ => s) ?_) ?_
  · intro j _
    refine ((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans_eq ?_
    change ‖v j‖ * ‖a (v j)‖ = s
    rw [h,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs,
      show ‖b (v j)‖ = _ from orthogonal_norm t _,v.norm_eq_one,one_mul,mul_one]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,le_refl]

theorem scalar_bound (v : OrthonormalBasis ι ℝ V) (hb : b ∈ K G)
    (hs : 0 ≤ s) (h : ∀ x, a x = s • b x) (hd : 2 ≤ d) :
    ‖normalPart v.toBasis ⊥ (operator a - 1)‖^2 ≤
      (finrank ℝ V:ℝ)*(s^d-1) - d*(tr (operator a) - finrank ℝ V) := by
  rw [scalar_distance v hb h]
  have k : (2:ℝ) ≤ d := by exact_mod_cast hd
  linarith only [mul_le_mul_of_nonneg_left (power_gap hs hd) (Nat.cast_nonneg (α:=ℝ) (finrank ℝ V)),
    mul_nonneg (sub_nonneg.mpr k) (sub_nonneg.mpr (scalar_trace hb hs h))]

end QINilpotent.PaperII.CompactCase
