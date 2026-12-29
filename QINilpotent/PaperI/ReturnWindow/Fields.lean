module

public import QINilpotent.PaperI.ReturnFixed.Residual
public import QINilpotent.PaperI.AreaWindow.Basic

/-! Paper I, equation (window). One sequence of potentials works for all letters above the threshold, with their physical derivatives. -/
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
variable [MeasurableSpace L] [BorelSpace L] (hν : IsAddHaarMeasure (ν.map e.exp.symm))
    [IsInvInvariant ν] [IsMulRightInvariant ν] [Fintype ι]
    (H : Stratified e δ i c) (v : Basis ι ℝ V)
    (l : Letters σ e (fun j => i (v j)) a)
    (hf : Continuous f)
    (add : ∀ g h, f (g*h) = f g + S.T g (f h)) (old : BoxCost k (sample σ f))
    (vel : ∀ j, Areas.Velocity e S (i (v j)) f (α j))
    (centred : ∀ j, α j ∈ (Space.fixed S ⊤).Wᗮ)

omit [IsTopologicalGroup G] [FiniteDimensional ℝ L] [IsProbabilityMeasure μ]
    [MeasurableSpace L] [BorelSpace L] [MeasurableSpace G] [BorelSpace G] [Fintype ι] in
include vel in
theorem velocity_origin (j : ι) :
    HasDerivAt (fun t : ℝ => f (e.exp (t • i (v j)))) (α j) 0 := by
  simpa only [one_mul,S.one] using vel j 1

omit [IsTopologicalGroup G] [MetricSpace G] [IsProbabilityMeasure μ] [MeasurableSpace G] in
theorem fixed_orthogonal (h : x ∈ (Space.fixed S ⊤).Wᗮ) (y : Hilbert μ)
    (b : ∀ g, S.T g y = y) : ⟪x,y⟫ = 0 :=
  (Submodule.mem_orthogonal' _ _).mp h _ (fun g _ => b g)

include hν H l add old vel centred

theorem fields (hs : 0 < s) (test : High (d.space μ) (ν.map e.exp.symm)
    (atHeight s (sampled e ν σ f hf))) :
    ∃ p : ℕ → Hilbert μ, Paid d s p ∧
      ∀ j, s < a j → ∃ z : ℕ → Hilbert μ, Paid d (s-a j) z ∧
        ∀ n, Generator S e (i (v j)) (p n) (α j - z n) := by
  obtain ⟨m,ht⟩ := test
  obtain ⟨φ,hφ⟩ := profile H (ν.map e.exp.symm) (order c m)
  refine ⟨potential ν σ hf φ,potential_paid hν hf old ht hs hφ,fun j hj => ?_⟩
  have b := velocity_origin v vel j
  have p := residual_paid hν H v l hf add old ht hφ j hj b (fixed_orthogonal (centred j))
  exact ⟨_,p,generator_potential l hf (stratifiedLaw H) add j (φ := φ)
    ((weight_mass hν φ).trans hφ.unit) b⟩

theorem windows (mom : ∀ j, PolyMoments μ (α j)) (hs : 0 < s)
    (test : High (Square μ) (ν.map e.exp.symm) (atHeight s (sampled e ν σ f hf))) :
    ∃ p : ℕ → Hilbert μ, ∀ j, s < a j → ∃ q : ℕ → Hilbert μ,
      Areas.ReturnWindow e S (i (v j)) (a j) s (α j) p q := by
  obtain ⟨p,hp,b⟩ := fields (d := .square) hν H v l hf add old vel centred hs test
  refine ⟨p,fun j hj => ?_⟩
  obtain ⟨z,hz,g⟩ := b j hj
  refine ⟨fun n => α j - z n,mom j,g,hp.square,?_⟩
  have he (n : ℕ) : (2^n : ℝ)^(a j-s) = ((2^n : ℝ)^(s-a j))⁻¹ := by
    rw [← Real.rpow_neg (by positivity),neg_sub]
  simp only [sub_sub_cancel,he]
  exact hz.square

end QINilpotent.PaperI.Returns
