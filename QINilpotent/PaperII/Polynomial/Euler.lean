module

public import QINilpotent.PaperII.Polynomial.Vanishing
public import QINilpotent.PaperII.Polynomial.EulerPrimitive

/-! The commutator of a constant derivative with the Euler operator
is the same derivative. Hence an Euler eigenvector with negative
eigenvalue and a finite bound on its words vanishes. -/
@[expose] public section
namespace QINilpotent.PaperII.Weak
open Module MeasureTheory Measure Filter Topology Set Metric
open scoped ContDiff

open FiniteType

variable {G L : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {Ω : Set G}
    [FiniteDimensional ℝ L] {F : Functional e Ω} {n : ℕ}

noncomputable def axis (L : Type*) [NormedAddCommGroup L] [NormedSpace ℝ L]
    [FiniteDimensional ℝ L] (j : Fin (finrank ℝ L)) :=
  ((finBasis ℝ L).coord j).toContinuousLinearMap

theorem axis_sum (x : L) : ∑ j, axis L j x • finBasis ℝ L j = x :=
  (finBasis ℝ L).sum_repr x

noncomputable def euler (e : ExpChart G L) (Ω : Set G) : End ℂ (Functional e Ω) :=
  ∑ j, (times (axis L j).contDiff).comp (weakOrd e Ω (finBasis ℝ L j))

theorem euler_apply (F : Functional e Ω) :
    euler e Ω F = ∑ j, times (axis L j).contDiff (weakOrd e Ω (finBasis ℝ L j) F) := by
  rw [euler,LinearMap.sum_apply]
  rfl

theorem weakOrd_sum (v : L) (F : Functional e Ω) :
    ∑ j, axis L j v • weakOrd e Ω (finBasis ℝ L j) F = weakOrd e Ω v F := by
  apply LinearMap.ext
  intro φ
  have eq : ∑ j, axis L j v • ordinary (finBasis ℝ L j) φ = ordinary v φ := by
    apply value_ext
    intro x
    rw [value_sum,ordinary_value]
    have s := congrArg (fderiv ℝ (value φ) x) (axis_sum v)
    rw [_root_.map_sum] at s
    simp only [map_smul] at s
    simpa only [← ordinary_value] using! s
  rw [LinearMap.sum_apply,weakOrd_apply,← eq,_root_.map_sum]
  simp only [LinearMap.smul_apply,weakOrd_apply,map_smul,smul_neg,Finset.sum_neg_distrib]

theorem times_deriv_axis (v : L) (j : Fin (finrank ℝ L)) (F : Functional e Ω) :
    times (smooth_direction (axis L j).contDiff v) F = axis L j v • F := by
  apply LinearMap.ext
  intro φ
  rw [times_apply,LinearMap.smul_apply,← map_smul]
  apply congrArg F
  apply value_ext
  intro x
  rw [timesTest_value,direction,(axis L j).hasFDerivAt.fderiv]
  rfl

theorem weakOrd_euler (v : L) (F : Functional e Ω) :
    weakOrd e Ω v (euler e Ω F) = weakOrd e Ω v F + euler e Ω (weakOrd e Ω v F) := by
  rw [euler_apply,_root_.map_sum,euler_apply]
  simp_rw [weakOrd_times,times_deriv_axis,weakOrd_comm v (finBasis ℝ L _) F]
  rw [Finset.sum_add_distrib,weakOrd_sum]

theorem euler_negative (h : killed (weakOrd e Ω) n F) {r : ℝ} (pos : 0 < r)
    (eig : euler e Ω F + r • F = 0) : F = 0 := by
  induction n generalizing F r with
  | zero => exact h.eq_zero
  | succ n ih =>
    have zero (v : L) : weakOrd e Ω v F = 0 := by
      apply ih (h.step v) (r := 1+r) (by positivity)
      have eq := congrArg (weakOrd e Ω v) eig
      rw [map_add,weakOrd_euler,LinearMap.map_smul_of_tower,map_zero,add_comm
        (weakOrd e Ω v F),add_assoc] at eq
      rwa [add_smul,one_smul]
    rw [euler_apply] at eig
    simp only [zero,map_zero,Finset.sum_const_zero,zero_add] at eig
    exact (smul_eq_zero.mp eig).resolve_left pos.ne'

end QINilpotent.PaperII.Weak
