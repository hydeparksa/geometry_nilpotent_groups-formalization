module

public import QINilpotent.PaperI.ListConjugate.Square

/-! Cauchy–Schwarz over the finite scale set and Hölder on the probability space. -/
@[expose] public section
namespace QINilpotent.PaperI.Transfer
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Measure PaperII
open scoped CompactlySupported

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → ℝ} {x y z : Hilbert μ} {u v : ℤ → Hilbert μ} {s : Finset ℤ}
    {p q : ℝ≥0∞} {C : ℝ} (h : p.toReal.HolderConjugate q.toReal)

include h

theorem test_square (m : ∀ i ∈ s, HasMoments μ (u i : Ω → ℝ)) (hc : 0 ≤ C)
    (b : ∀ v : ℤ → Hilbert μ, (∀ i ∈ s, HasMoments μ (v i : Ω → ℝ)) →
      ∑ i ∈ s, ⟪v i,u i⟫ ≤ C * lpNorm (Shape.square.field s v) p μ) :
    lpNorm (Shape.square.field s u) q μ ≤ C := by
  apply test_positive h (Shape.square.moments m) (square_nonneg s u) hc
  intro z _ mz
  have ht : p ≠ ∞ := by
    intro ht
    have d := h.pos
    simp [ht] at d
  obtain ⟨v,mv,d,e⟩ := norming_square s u mz ht
  rw [e]
  exact (b v mv).trans (mul_le_mul_of_nonneg_left d hc)

theorem square_holder [IsProbabilityMeasure μ]
    (mv : ∀ i ∈ s, HasMoments μ (v i : Ω → ℝ))
    (mu : ∀ i ∈ s, HasMoments μ (u i : Ω → ℝ)) :
    ∑ i ∈ s, ⟪v i,u i⟫ ≤
      lpNorm (Shape.square.field s v) p μ * lpNorm (Shape.square.field s u) q μ := by
  rw [scalar_inner_sum]
  have V := Shape.square.moments mv
  have U := Shape.square.moments mu
  apply le_trans _ (conjugate_bound h V U (square_nonneg _ _) (square_nonneg _ _))
  apply integral_mono (integrable_finsetSum _ (fun i _ => L2.integrable_inner (v i) (u i)))
    (V.mul U).integrable
  intro ω
  change (∑ i ∈ s, u i ω * v i ω) ≤ Shape.square.field s v ω * Shape.square.field s u ω
  refine (le_abs_self _).trans ((sq_le_sq₀ (abs_nonneg _)
    (mul_nonneg (square_nonneg _ _ _) (square_nonneg _ _ _))).mp ?_)
  rw [sq_abs,mul_pow,Shape.field,Shape.field,Shape.read_sq,Shape.read_sq,mul_comm]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem test_nonnegative (m : HasMoments μ (x : Ω → ℝ)) (hx : 0 ≤ x) (hc : 0 ≤ C)
    (b : ∀ z : Hilbert μ, 0 ≤ z → HasMoments μ (z : Ω → ℝ) →
      ⟪z,x⟫ ≤ C * lpNorm z p μ) :
    lpNorm x q μ ≤ C := by
  rw [← lpNorm_abs m.meas]
  apply test_positive h m.abs (fun _ => abs_nonneg _) hc
  intro z hz mz
  have e := b z hz mz
  rw [L2.inner_def] at e
  apply le_trans (le_of_eq _) e
  apply integral_congr_ae
  filter_upwards [(Lp.coeFn_nonneg _).mpr hx] with ω ho
  exact congrArg (· * z ω) (abs_of_nonneg ho)

end QINilpotent.PaperI.Transfer
