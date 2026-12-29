module

public import QINilpotent.PaperI.ListBand.Cost

/-! The square estimates at finite sets of scales. The three constants are
independent of the action. -/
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

theorem direct {D : ℝ} {q : Shape}
    (mu : ∀ i ∈ s, HasMoments μ (u i : Ω → ℝ)) (mx : HasMoments μ (x : Ω → ℝ))
    (hu : ∀ j ∈ s, |u j| ≤ x) (hD : 0 ≤ D) (l2 : Restricted q s T u x D)
    (hp : 2 ≤ p) (ht : p ≠ ∞) :
    lpNorm (q.field s (fun i => T i (u i))) p μ ≤
      transferCost M C R ρ D p * lpNorm x p μ := by
  apply le_trans _ (b.estimate av.toAverages av.mass (fun _ _ => av.moments _ _ mx)
    mu mx hu hD l2 hp ht)
  apply lp_le_ae (q.measurable _ _).aestronglyMeasurable
    (q.maximal_moments (fun i hi => b.moments i _ (mu i hi)) p ht)
  refine Eventually.of_forall fun ω => ?_
  rw [Shape.field,Shape.maximal,abs_of_nonneg (q.nonneg _ _),abs_of_nonneg (q.trunc_nonneg _ _)]
  exact q.read_le_trunc _ _

theorem diagonal {D : ℝ} (hD : 0 ≤ D) (h : ∀ i x, ‖T i x‖ ≤ D * ‖x‖)
    (mu : ∀ i ∈ s, HasMoments μ (u i : Ω → ℝ)) (hp : 2 ≤ p) (ht : p ≠ ∞) :
    lpNorm (Shape.square.field s (fun i => T i (u i))) p μ ≤
      transferCost M C R ρ D p * lpNorm (Shape.square.field s u) p μ := by
  rw [← lp_ae p (Shape.vector_ae s u)]
  exact b.direct av mu (Shape.vector_moments mu) (fun _ hj => Shape.vector_majorises _ hj)
    hD (Restricted.diagonal h s u) hp ht

theorem analysis (h : Almost U R' ρ) (hr : 0 ≤ R')
    (adj : ∀ i x y, ⟪T i x,y⟫ = ⟪x,U i y⟫) (s : Finset ℤ)
    (mx : HasMoments μ (x : Ω → ℝ)) (hp : 2 ≤ p) (ht : p ≠ ∞) :
    lpNorm (Shape.square.field s (fun i => T i x)) p μ ≤
      transferCost M C R ρ (Real.sqrt (R' * total ρ)) p * lpNorm x p μ := by
  have hh := b.direct av (fun _ _ => mx) (moments_abs mx) (fun _ _ => le_rfl)
    (Real.sqrt_nonneg _) (Restricted.analysis h hr b.ratio b.small adj s x) hp ht
  rwa [lp_ae _ (Lp.coeFn_abs x),show lpNorm (fun ω => |x ω|) p μ =
    lpNorm x p μ from lpNorm_abs mx.meas _] at hh

theorem synthesis (a : Averages B M' C' d') (h : Almost T R' ρ)
    (e : Approx T B R' ρ) (hr : 0 ≤ R')
    (mu : ∀ i ∈ s, HasMoments μ (u i : Ω → ℝ)) (hp : 2 ≤ p) (ht : p ≠ ∞) :
    lpNorm (∑ i ∈ s, T i (u i) : Hilbert μ) p μ ≤
      transferCost M C R ρ (cotlarCost C' R' ρ) p * lpNorm (Shape.square.field s u) p μ := by
  have l : Restricted Shape.scalar s T u (Shape.vector s u) (cotlarCost C' R' ρ) :=
    Restricted.synthesis a h e b.ratio b.small hr s u
  have hh := b.direct av mu (Shape.vector_moments mu) (fun _ hj => Shape.vector_majorises _ hj)
    (Real.sqrt_nonneg _) l hp ht
  rw [lp_ae _ (Shape.vector_ae s u),← lp_ae _ (Shape.scalar_eq s (fun i => T i (u i))),
    lp_ae _ (Lp.coeFn_abs _)] at hh
  exact (lpNorm_abs (Lp.memLp _).aestronglyMeasurable _).ge.trans hh

end Band

end QINilpotent.PaperI.Transfer
