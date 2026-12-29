module

public import QINilpotent.PaperII.SymbolComplexDominance.Lower

/-! The matrix coefficient of a highest vector is nonnegative on every positive root coroot. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolComplex
open SymbolTest Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped TensorProduct ComplexConjugate RealInnerProductSpace InnerProduct ContDiff

universe uv
variable {G L : Type*} {V : Type uv} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {n j k r q : ℕ}
    {u v : V} {C : Chain L n} {B : Chain L (n+1)}
    {A : L →L[ℝ] L} {X B P : V →L[ℝ] V}
variable {x' y' : Vec L} {u' v' : Vec V} {C' : Vec (Chain L n)} {B' : Vec (Chain L (n+1))}
    {α : Dual ℂ (Vec L)} {ξ : Dual ℂ (Vec V)}
variable {E J : Type*} [AddCommMonoid E] [Module ℝ E] [Module.Finite ℝ E]
    [AddCommMonoid J] [Module ℝ J] [Module.Finite ℝ J]
    {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {G₀ : Subgroup (V ≃ₗ[ℝ] V)} {u₀ : (V →L[ℝ] V) → End ℝ E}
    {X' Y' : Vec (V →L[ℝ] V)}
variable {ι : Type*} {σ θ κ δ ν μ : ι → ℝ}
variable {K : ChamberC H ι} {ρ : Dual ℂ (Vec V)} {R : Cohomology H n q M}
variable {T U : Submodule ℝ (V →L[ℝ] V)} {Y : T}
    {χ ψ : T →ₗ[ℝ] ℝ}
variable {Γ : ChamberC H (Axes (fullGroup H.horizontal) T U)}
    {β γ : Axes (fullGroup H.horizontal) T U → ℝ}
variable {F A' Z W : V →L[ℝ] V}
variable {d : Aligned H Y U}
variable {η : Axes (fullGroup H.horizontal) T U → ℝ} {a : Adjusts d F}
variable {u₁ v₁ : Vec M} {l : Dual ℂ (Vec M)}
namespace ChamberC

section
variable (A₁ : Vec (V →L[ℝ] V) →ₗ[ℂ] End ℂ (Vec M))

noncomputable def expectation (v : Vec M) : Dual ℂ (Vec (V →L[ℝ] V)) :=
  ((euclid M).h v v)⁻¹ • (((euclid M).h v).comp (A₁.flip v))

omit [FiniteDimensional ℝ M] [FiniteDimensional ℝ V] in
theorem expectation_eigen (v : u₁ ≠ 0) {r : ℝ} (t : A₁ X' u₁ = (r : ℂ) • u₁) :
    expectation A₁ u₁ X' = (r : ℂ) := by
  rw [expectation,LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.flip_apply,t,map_smul,
    smul_eq_mul,smul_eq_mul,mul_left_comm,inv_mul_cancel₀ ((euclid M).h_ne v),mul_one]

omit [FiniteDimensional ℝ M] in
theorem expectation_comm
    (ad : ∀ X x y, (euclid M).h (A₁ X x) y = (euclid M).h x (A₁ (starOp X) y))
    (eq : A₁ (starOp X') (A₁ X' u₁) = A₁ (comm V (starOp X') X') u₁) :
    (expectation A₁ u₁ (rootH X')).re =
      ((euclid M).h u₁ u₁).re⁻¹ * ((norm2 X')⁻¹ * ((euclid M).h (A₁ X' u₁) (A₁ X' u₁)).re) := by
  rw [expectation,LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.flip_apply,rootH,
    map_smul A₁,LinearMap.smul_apply,← eq,map_smul,← ad,smul_eq_mul,smul_eq_mul]
  have b (x) : (((euclid M).h x x).re : ℂ) = (euclid M).h x x :=
    Complex.conj_eq_iff_re.mp ((euclid M).h_sym x x)
  rw [← b (A₁ X' u₁),← b u₁,← Complex.ofReal_inv,← Complex.ofReal_inv,
    ← Complex.ofReal_mul,← Complex.ofReal_mul,Complex.ofReal_re]
  simp only [Complex.ofReal_re]

end

variable (p : PolarGroup (fullGroup H.horizontal)) (h : K.Hermitian)
    {α₁ : ι → ℝ}
include p h

theorem horizontal_nonneg (m : K.Maximal μ) (k : Eig K.hor μ u')
    (a : K.At (-α₁) X') (t : 0 < α₁ K.dir) :
    0 ≤ (expectation (dv H) u' (rootH X')).re := by
  have b := a.star p h
  rw [neg_neg] at b
  have e := (diffV _).leibnizC (mem_algebra (closed_full H) b.1)
    (mem_algebra (closed_full H) a.1) u'
  change dv H (starOp X') (dv H X' u') =
    dv H X' (dv H (starOp X') u') + dv H (comm V (starOp X') X') u' at e
  rw [b.raise_zero t m k,map_zero,zero_add] at e
  rw [expectation_comm (dv H) (dv_adj H) e]
  exact mul_nonneg (inv_nonneg.mpr ((euclid V).h_nonneg _))
    (mul_nonneg (inv_nonneg.mpr ((hilbert V).h_nonneg _)) ((euclid V).h_nonneg _))

theorem summit_expectation (w : K.Summit R θ u₁) (v : u₁ ≠ 0)
    (a : K.At (-α₁) X') (n : X' ≠ 0) (t : 0 < α₁ K.dir) :
    0 ≤ (expectation (dm R) u₁ (rootH X')).re ∧
    (dm R X' u₁ ≠ 0 → 0 < (expectation (dm R) u₁ (rootH X')).re) := by
  have b := a.star p h
  rw [neg_neg] at b
  have e := (diffM (closed_full H) R.ρ).leibnizC (mem_algebra (closed_full H) b.1)
    (mem_algebra (closed_full H) a.1) u₁
  change dm R (starOp X') (dm R X' u₁) =
    dm R X' (dm R (starOp X') u₁) + dm R (comm V (starOp X') X') u₁ at e
  rw [w.top _ _ b t,map_zero,zero_add] at e
  rw [expectation_comm (dm R) (dm_adj R) e]
  have u := inv_pos.mpr ((euclid M).h_pos v)
  have x := inv_pos.mpr ((hilbert V).h_pos n)
  exact ⟨mul_nonneg u.le (mul_nonneg x.le ((euclid M).h_nonneg _)),
    fun z => mul_pos u (mul_pos x ((euclid M).h_pos z))⟩

end ChamberC

end SymbolComplex

end QINilpotent.PaperII
