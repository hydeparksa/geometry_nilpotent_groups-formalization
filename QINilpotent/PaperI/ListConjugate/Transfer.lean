module

public import QINilpotent.PaperI.ListConjugate.Pairing
public import QINilpotent.PaperI.ListTransfer.Finite

/-! The square parts of (transfer) at the conjugate exponent. The synthesis and diagonal constants are those of the direct estimate. -/
@[expose] public section
namespace QINilpotent.PaperI.Transfer
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Measure PaperII
open scoped CompactlySupported

variable {G : Type*} [Group G] [TopologicalSpace G]
    {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {σ : DyadicLaw G}
variable {D ρ R N : ℝ} {f k : C_c(G, ℝ)}

variable [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L]
    [MeasurableSpace G] [BorelSpace G] {ν : Measure G} [IsTopologicalGroup G]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Action G (Hilbert μ)} [IsHaarMeasure ν]
    (hS : S.Strong) (P : Spatial S) (H : Control σ e ν R N)

variable [IsProbabilityMeasure μ] [IsInvInvariant ν] {p q : ℝ≥0∞}
    {s : Finset ℤ} {u : ℤ → Hilbert μ} {x y : Hilbert μ}
    (hp : 2 ≤ p) (ht : p ≠ ∞) (h : p.toReal.HolderConjugate q.toReal)

namespace Control

include P H hp ht h

theorem conjugate_analysis [T2Space G] (hf : Regular e R N f) (hm : ∫ g, f g ∂ν = 0)
    (s : Finset ℤ) (mx : HasMoments μ (x : Ω → ℝ)) :
    lpNorm (Shape.square.field s (fun i => σ.kernel ν hS f i x)) q μ ≤
      H.price H.write p * lpNorm x q μ := by
  have K := H.price_poly (a := H.write) (Real.sqrt_nonneg _)
  apply test_square h (fun i _ => σ.kernel_moments ν hS P f i x mx)
    (mul_nonneg (K.nonneg _) lpNorm_nonneg)
  intro v mv
  have e (i : ℤ) : ⟪v i,σ.kernel ν hS f i x⟫ =
      ⟪σ.kernel ν hS (reflect f) i (v i),x⟫ := by
    rw [real_inner_comm,σ.kernel_adjoint,real_inner_comm]
  simp_rw [e,← sum_inner]
  have b := H.synthesis hS P hf.reverse ((mass_reflect ν f).trans hm) mv hp ht
  have z := moments_sum (s := s) (u := fun i => σ.kernel ν hS (reflect f) i (v i))
    (fun i hi => σ.kernel_moments ν hS P _ _ _ (mv i hi))
  exact (inner_holder h z mx).trans
    ((mul_le_mul_of_nonneg_right b lpNorm_nonneg).trans_eq (mul_right_comm _ _ _))

theorem conjugate_diagonal [T2Space G] (hf : Regular e R N f)
    (mu : ∀ i ∈ s, HasMoments μ (u i : Ω → ℝ)) :
    lpNorm (Shape.square.field s (fun i => σ.kernel ν hS f i (u i))) q μ ≤
      H.price H.mass p * lpNorm (Shape.square.field s u) q μ := by
  have K := H.price_poly H.mass_nonneg
  apply test_square h (fun i hi => σ.kernel_moments ν hS P _ _ _ (mu i hi))
    (mul_nonneg (K.nonneg _) lpNorm_nonneg)
  intro v mv
  have e (i : ℤ) : ⟪v i,σ.kernel ν hS f i (u i)⟫ =
      ⟪σ.kernel ν hS (reflect f) i (v i),u i⟫ := by
    rw [real_inner_comm,σ.kernel_adjoint,real_inner_comm]
  simp_rw [e]
  have b := H.diagonal hS P hf.reverse mv hp ht
  have z (i : ℤ) (hi : i ∈ s) := σ.kernel_moments ν hS P (reflect f) i (v i) (mv i hi)
  exact (square_holder h z mu).trans
    ((mul_le_mul_of_nonneg_right b lpNorm_nonneg).trans_eq (mul_right_comm _ _ _))

end Control

end QINilpotent.PaperI.Transfer
