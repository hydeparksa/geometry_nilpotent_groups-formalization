module

public import QINilpotent.PaperI.ListBand.Direct

/-! Two consequences used for products and areas. Both are proved from the
local estimates, so no change of probability space is involved. -/
@[expose] public section
namespace QINilpotent.PaperI.Transfer
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {x y z : Hilbert μ} {u v : ℤ → Hilbert μ} {s : Finset ℤ}
variable {ρ C M R : ℝ} {d : ℤ}
    {T U A : ℤ → Hilbert μ →L[ℝ] Hilbert μ}
variable {G : Type*} [Group G] {K : Set G}
    {S : ℤ → Action G (Hilbert μ)} {P : ∀ i, Spatial (S i)}

variable [IsProbabilityMeasure μ] {p : ℝ≥0∞}
    {B : ℤ → Hilbert μ →L[ℝ] Hilbert μ} {M' C' R' : ℝ} {d' : ℤ}

namespace Band

variable (b : Band P K T A R ρ) (av : Positive A M C d)

include b av

theorem truncate (a : Averages B M' C' d') (h : Almost U R' ρ)
    (e : Approx U B R' ρ) (hr : 0 ≤ R') (adj : ∀ i x y, ⟪T i x,y⟫ = ⟪x,U i y⟫)
    (mu : ∀ i ∈ s, HasMoments μ (u i : Ω → ℝ)) (hp : 2 ≤ p) (ht : p ≠ ∞) :
    lpNorm (Shape.square.field s (fun i => T i (∑ j ∈ headSet s i, u j))) p μ ≤
      transferCost M C R ρ (cotlarCost C' R' ρ) p *
      lpNorm (∑ j ∈ s, |u j| : Hilbert μ) p μ := by
  refine b.direct av ?_ (moments_sum (fun j hj => moments_abs (mu j hj)))
    (fun i _ => prefix_majorise s u i) (Real.sqrt_nonneg _)
    (Restricted.truncated a h e b.ratio b.small hr adj s u) hp ht
  exact fun i _ => moments_sum fun j hj => mu j (Finset.mem_filter.mp hj).1

theorem positive (a : Averages T M' C' d') (hu : ∀ i ∈ s, 0 ≤ u i)
    (mu : ∀ i ∈ s, HasMoments μ (u i : Ω → ℝ)) (hp : 2 ≤ p) (ht : p ≠ ∞) :
    lpNorm (∑ i ∈ s, T i (u i) : Hilbert μ) p μ ≤
      transferCost M C R ρ (2*C') p * lpNorm (∑ j ∈ s, u j : Hilbert μ) p μ := by
  have n (j : ℤ) (hj : j ∈ s) : |u j| ≤ ∑ j ∈ s, u j := by
    rw [abs_of_nonneg (hu _ hj)]
    exact Finset.single_le_sum hu hj
  have hh := b.direct av mu (moments_sum mu) n (mul_nonneg (by norm_num) a.enlarge)
    (Restricted.positive a hu) hp ht
  rw [← lp_ae _ (Shape.scalar_eq s (fun i => T i (u i))),lp_ae _ (Lp.coeFn_abs _)] at hh
  exact (lpNorm_abs (Lp.memLp _).aestronglyMeasurable _).ge.trans hh

end Band

end QINilpotent.PaperI.Transfer
