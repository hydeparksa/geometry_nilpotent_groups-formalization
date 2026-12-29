module

public import QINilpotent.PaperI.ReturnSeries.Tails

/-! The synthesis half of transfer gives uniform summability for adjoint averages of a square family. Negative scales are allowed. -/
@[expose] public section
namespace QINilpotent.PaperI.Returns
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Measure Estimates Transfer
open PaperII (Dilations Stratified OrthogonalAction)
open PaperII.OrthogonalAction (diff)
open Areas (Bound BoxCost sample sample_cont paired shifted shifted_cont atHeight atHeight_apply)
open scoped CompactlySupported

variable {G L V ι : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {σ : DyadicLaw G} {w : ι → L} {a : ι → ℝ}
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ}
    {φ ψ : Kernel e} {m : ℕ}
variable [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
    [IsHaarMeasure ν]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Action G (Hilbert μ)} {x y : Hilbert μ} {f : G → Hilbert μ}
    {s : ℝ} {α : ι → Hilbert μ}
variable [FiniteDimensional ℝ L] [IsProbabilityMeasure μ]
    {K : ℝ≥0∞ → ℝ} {a₀ b k : ℝ} {d : Mode}
variable [IsInvInvariant ν] [MeasurableSpace L] [BorelSpace L]
    {D ρ : ℝ} {u : ℕ → Hilbert μ} {z : ℕ → ℕ → ℤ}
    (hν : IsAddHaarMeasure (ν.map e.exp.symm)) (hS : S.Strong) (P : Spatial S)
    (law : smoothLaw e) (hσ : Shrinks σ e D ρ)

noncomputable def dual (ν : Measure G) [IsHaarMeasure ν] (σ : DyadicLaw G)
    (hS : S.Strong) (φ : Kernel e) (m : ℤ) :=
  σ.kernel ν hS (reflect (weight φ)) m

omit [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L] [IsProbabilityMeasure μ] in
theorem inner_dual (σ : DyadicLaw G) (m : ℤ) (φ : Kernel e) (x y : Hilbert μ) :
    ⟪x,dual ν σ hS φ m y⟫ = ⟪σ.kernel ν hS (weight φ) m x,y⟫ :=
  (σ.kernel_adjoint ν hS (weight φ) m x y).symm

include P law hν hσ in
theorem synthesis (hm : ∫ g, φ.val g ∂ν = 0)
    (hz : ∀ j, Function.Injective (z j)) (h : Areas.Squares u) :
    UniformSeries (fun j n => dual ν σ hS φ (z j n) (u n)) := by
  obtain ⟨R,N,hf⟩ := weight_regular φ
  obtain ⟨_,_,r,w,⟨A⟩⟩ := hσ.control law hν R N
  obtain ⟨U,hU,a⟩ := h.raw.majorant
  have K := A.price_poly (a := A.write) (Real.sqrt_nonneg _)
  have he : ∫ g, reflect (weight φ) g ∂ν = 0 :=
    (mass_reflect ν (weight φ)).trans hm
  let T (j n : ℕ) := dual ν σ hS φ (z j n) (u n)
  have b (j : ℕ) (s : Finset ℕ) (p : ℝ≥0∞) (hp : 2 ≤ p) (ht : p ≠ ∞) :
      size p (∑ n ∈ s, T j n) ≤
        A.price A.write p * lpNorm (squareNorm s (fun n => (u n : Ω → ℝ))) p μ :=
    A.synthesis_image hS P (hf.reverse.mono r w) he (hz j) s h.raw.all hp ht
  refine ⟨⟨_,cost_mul K (poly_norm hU),fun j s => ?_⟩,fun ε hε => ?_⟩
  · exact ⟨All.sum (fun n _ => σ.kernel_moments ν hS P _ _ _ (h.raw.all n)),
      fun p hp ht => (b j s p hp ht).trans (mul_le_mul_of_nonneg_left
        (squareNorm_bound h.raw.all hU (a s) ht) (K.nonneg p))⟩
  · let C := A.price A.write 2 + 1
    have hc : 0 < C := add_pos_of_nonneg_of_pos (K.nonneg 2) zero_lt_one
    obtain ⟨s,t⟩ := square_tails h _ (div_pos hε hc)
    refine ⟨s,fun j f hf => ?_⟩
    rw [← size_two]
    apply (b j f 2 le_rfl (by simp)).trans
    exact (mul_le_mul (le_add_of_nonneg_right zero_le_one) (t f hf) lpNorm_nonneg hc.le).trans_eq
      (mul_div_cancel₀ _ hc.ne')

end QINilpotent.PaperI.Returns
