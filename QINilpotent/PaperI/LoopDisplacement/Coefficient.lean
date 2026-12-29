module

public import QINilpotent.PaperI.LoopDisplacement.Terms

/-! Uniform boundedness of the normalised conjugate on the auxiliary exponent chart. -/
@[expose] public section
namespace QINilpotent.PaperI.Loops
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {n : ℕ} (C : CentralFiltration e n)
    {N : Submodule ℝ L} {J : Subgroup G} (m : e.matches J N)
    {c : ℕ} (F : Geometry.Free.Model N c) (le : n ≤ c)
variable {X Y : L} {Z : F.L} {a b d : ℝ} (hX : X ∈ N)
    (hz : Z ∈ stratum F.e F.i 1) (hy : F.linear C le N.subtype Z = Y)

open scoped Classical

noncomputable def coefficient (e : ExpChart G L) (X Y : L) (d R s t : ℝ) (j : ℕ) :=
  if sourceTerm e X Y j = 0 then 0 else
    s^j * t / (R^d)^(j+2)

omit [FiniteDimensional ℝ L] in
theorem coefficient_bound (rel : Relative e X Y b d)
    {R s t K : ℝ} (hr : 1 ≤ R) (hs : |s| ≤ K*R) (ht : |t| ≤ R^b) (j : ℕ) :
    |coefficient e X Y d R s t j| ≤ K^j := by
  have hr' : 0 < R := by linarith
  have hk := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hs) hr'
  unfold coefficient
  split_ifs with h
  · rw [abs_zero]; positivity
  rw [abs_div,abs_of_pos (by positivity : 0 < (R^d)^(j+2)),abs_mul,abs_pow,
    div_le_iff₀ (by positivity)]
  refine (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hs j) ht (abs_nonneg _)
    (by positivity)).trans ?_
  rw [mul_pow,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he := Real.rpow_le_rpow_of_exponent_le hr (rel j h)
  rw [Real.rpow_add hr',Real.rpow_natCast,Real.rpow_mul hr'.le,
    show (j:ℝ)+2 = ((j+2:ℕ):ℝ) by simp,Real.rpow_natCast] at he
  exact he

end QINilpotent.PaperI.Loops
