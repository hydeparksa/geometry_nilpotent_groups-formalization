module

public import QINilpotent.PaperI.ReturnSeries.Telescope

/-! At equal scales use a high-moment primitive of the increment kernel. Its derivative lands on the mass-one convolution. -/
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
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ} {H : Stratified e δ i c}
    {φ ψ : Kernel e} {m : ℕ}
variable [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
    [IsHaarMeasure ν]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Action G (Hilbert μ)} {x y : Hilbert μ} {f : G → Hilbert μ}
    {s : ℝ} {α : ι → Hilbert μ}
variable [IsInvInvariant ν] [FiniteDimensional ℝ L]
    (l : Letters σ e w a) (hS : S.Strong) (law : smoothLaw e)
    (hf : Continuous f) (add : ∀ g h, f (g*h) = f g + S.T g (f h))
variable [IsProbabilityMeasure μ] [MeasurableSpace L] [BorelSpace L]
    [IsMulRightInvariant ν] [Fintype ι] {D ρ : ℝ} (P : Spatial S)
    (hν : IsAddHaarMeasure (ν.map e.exp.symm)) (hσ : Shrinks σ e D ρ)
    {k : ι → Kernel e}

include l P hν hσ add

theorem initial_series (φ : Kernel e) (hm : ∀ j, ∫ g, (k j).val g ∂ν = 0)
    (eq : ∑ j, diff law (w j) (k j) = ψ)
    (hs : ∀ j, Areas.Squares (fun n => sampled e ν σ f hf n (k j))) :
    UniformSeries (fun _ n => dual ν σ hS φ n (sampled e ν σ f hf n ψ)) := by
  rw [← eq]
  simp_rw [_root_.map_sum]
  apply UniformSeries.sum Finset.univ
  intro j _
  simp_rw [diagonal_transfer l hS law hf add j _ φ (hm j)]
  apply UniformSeries.neg
  exact synthesis (u := fun n => sampled e ν σ f hf n (k j)) (z := fun _ n => n)
    hν hS P law hσ (OrthogonalAction.integral_diff ν law φ (w j))
    (fun _ => Int.ofNat_injective) (hs j)

omit [IsMulRightInvariant ν] [Fintype ι] in
theorem fine_series (j : ι) (hφ : ∫ g, φ.val g ∂ν = 0) (hm : ∫ g, ψ.val g ∂ν = 0)
    (hs : Areas.Squares (fun n => sampled e ν σ f hf n (diff law (w j) ψ))) :
    UniformSeries (fun m n => ∑ d ∈ Finset.range m,
      dual ν σ hS (diff law (w j) φ) ((n:ℤ)-d) (sampled e ν σ f hf n ψ)) := by
  simp_rw [fine_transfer l hS law hf add j _ _ φ hm]
  apply UniformSeries.geometric _ (by positivity)
    (inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (l.positive j)))
  apply UniformSeries.neg
  exact synthesis (z := fun d n => (n:ℤ)-d) hν hS P law hσ hφ
    (fun d n b e => by change (n:ℤ)-d = b-d at e; omega) hs

omit [IsMulRightInvariant ν] in
theorem finer_series (hφ : ∀ j, ∫ g, (k j).val g ∂ν = 0)
    (eq : ∑ j, diff law (w j) (k j) = φ)
    (hm : ∫ g, ψ.val g ∂ν = 0)
    (hs : ∀ j, Areas.Squares (fun n => sampled e ν σ f hf n (diff law (w j) ψ))) :
    UniformSeries (fun m n => ∑ d ∈ Finset.range m,
      dual ν σ hS φ ((n:ℤ)-d) (sampled e ν σ f hf n ψ)) := by
  rw [← eq]
  simp_rw [dual_sum]
  have e (m n : ℕ) := Finset.sum_comm (s := Finset.range m) (t := Finset.univ)
    (f := fun d j => dual ν σ hS (diff law (w j) (k j)) ((n:ℤ)-d)
      (sampled e ν σ f hf n ψ))
  simp_rw [e]
  apply UniformSeries.sum Finset.univ
  exact fun j _ => fine_series l hS law hf add P hν hσ j (hφ j) hm (hs j)

end QINilpotent.PaperI.Returns
