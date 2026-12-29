module

public import QINilpotent.PaperI.ReturnSeries.Endpoint

/-! Paper I, Return at height zero. Pass to the limit in the integrated identity on each line and then use algebraic generation. -/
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

section Flows

variable {G L V ι : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {σ : DyadicLaw G} {w : ι → L} {a : ι → ℝ}
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ}
    {φ ψ : Kernel e} {m : ℕ}
variable
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Action G (Hilbert μ)} {x y : Hilbert μ} {f : G → Hilbert μ}
    {s : ℝ} {α : ι → Hilbert μ}
variable {X : L} {t : ℝ} {u : ℕ → Hilbert μ}
variable {K : ℝ≥0∞ → ℝ} {a₀ : ℝ} {z : Hilbert μ} {p q : ℕ → Hilbert μ}
    {U : Areas.Flow μ}

theorem primitive_vanishes (U : Areas.Flow μ) {u : ℕ → Hilbert μ}
    (hu : Tendsto u atTop (𝓝 0)) (t : ℝ) :
    Tendsto (fun n => U.primitive t (u n)) atTop (𝓝 0) := by
  have b (n : ℕ) : ‖U.primitive t (u n)‖ ≤ ‖u n‖ * |t-(0:ℝ)| :=
    intervalIntegral.norm_integral_le_of_norm_le_const
      (fun r _ => (U.S.norm (Multiplicative.ofAdd r) (u n)).le)
  exact squeeze_zero_norm b (by simpa only [norm_zero,zero_mul] using hu.norm.mul_const |t-0|)

theorem integrated_limit (I : Areas.Letter e σ S X a₀)
    (g : ∀ n, Generator S e X (p n) (y - q n))
    (hp : Tendsto p atTop (𝓝 x)) (hq : Tendsto q atTop (𝓝 0)) (t : ℝ) :
    I.flow.primitive t y = S.T (e.exp (t • X)) x - x := by
  have h := (tendsto_const_nhds (x := I.flow.primitive t y) |>.sub
    (primitive_vanishes I.flow hq t))
  rw [sub_zero] at h
  have b := (((S.T (e.exp (t • X))).continuous.tendsto _).comp hp).sub hp
  refine tendsto_nhds_unique (h.congr' (Eventually.of_forall fun n => ?_)) b
  rw [← I.flow.primitive_sub]
  exact primitive_difference I (g n) t

theorem atHeight_zero (u : Family e μ) : atHeight 0 u = u := by
  funext n
  exact LinearMap.ext fun φ => by simp [atHeight_apply]

end Flows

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
    (hS : S.Strong) (P : Spatial S)

include hν H l add old vel centred hS P

theorem primitive (high : High (Square μ) (ν.map e.exp.symm) (sampled e ν σ f hf)) :
    ∃ x : Hilbert μ, PolyMoments μ x ∧ ∀ g, f g = S.T g x - x := by
  obtain ⟨m,ht⟩ := high
  obtain ⟨φ,hφ⟩ := profile H (ν.map e.exp.symm) (order c m)
  obtain ⟨x,hx,t⟩ := potential_limit hν H v l hf add old hS P ht hφ
  refine ⟨x,hx,primitive_of_lines H v add (fun j z => ?_)⟩
  have hα := velocity_origin v vel j
  have b := residual_paid (d := .square) (s := 0) hν H v l hf add old
    (by rw [atHeight_zero]; exact ht) hφ j (l.positive j) hα (fixed_orthogonal (centred j))
  have g := generator_potential l hf (stratifiedLaw H) add j (φ := φ)
    ((weight_mass hν φ).trans hφ.unit) hα
  rw [flow_value (l.letter hS P j) add (vel j)]
  exact integrated_limit _ g t (b.vanishes (sub_neg.mpr (l.positive j))) z

end QINilpotent.PaperI.Returns
