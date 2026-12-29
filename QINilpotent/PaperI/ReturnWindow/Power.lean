module

public import QINilpotent.PaperI.ReturnWindow.Integral

/-! Paper I, Return at positive height. Every eligible letter has its full physical power, for both signs of time and every shorter segment. -/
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

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {B C : ℕ → Ω → ℝ} {K : ℝ≥0∞ → ℝ} {x y : Hilbert μ}
    {u v : ℕ → Hilbert μ} {s a b q : ℝ} {d : Mode}

theorem round_signed {F : ℝ → Hilbert μ} (ha : 0 < a) (hs : 0 < s) (hK : Allowance K)
    (b : ∀ n : ℕ, ∀ t : ℝ, |t| ≤ (2^n : ℝ)^a →
      Bound (fun p => K p * (2^n : ℝ)^s) (F t)) :
    ∃ B : ℝ≥0∞ → ℝ, Allowance B ∧ ∀ R : ℝ, 1 ≤ R → ∀ t : ℝ, |t| ≤ R →
      Bound (fun p => B p * R^(s/a)) (F t) := by
  refine ⟨_,hK.scale (show 0 ≤ (2 : ℝ)^s by positivity),fun R hR t ht => ?_⟩
  obtain ⟨n,hl,hr⟩ := exists_nat_pow_near hR (Real.one_lt_rpow (by norm_num : (1:ℝ) < 2) ha)
  have he : |t| ≤ (2^(n+1) : ℝ)^a := by rw [length_pow]; exact ht.trans hr.le
  refine (b (n+1) t he).mono fun p => ?_
  have h := Real.rpow_le_rpow (by positivity) hl (show 0 ≤ s/a by positivity)
  rw [← length_pow,← Real.rpow_mul (by positivity),mul_div_cancel₀ _ ha.ne'] at h
  rw [length_succ,mul_comm _ ((2 : ℝ)^s),mul_left_comm,← mul_assoc]
  exact mul_le_mul_of_nonneg_left h (mul_nonneg (by positivity) (hK.nonneg _))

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

include hν H l add old vel centred

theorem power (hS : S.Strong) (P : Spatial S) (hs : 0 < s)
    (test : High (BoundedSeq μ) (ν.map e.exp.symm) (atHeight s (sampled e ν σ f hf)))
    (j : ι) (hj : s < a j) :
    RayPower e (fun g p => size p (f g)) (i (v j)) (s/a j) ∧
    (l.letter hS P j).flow.Fresh (s/a j) (α j) := by
  obtain ⟨p,hp,b⟩ := fields (d := .single) hν H v l hf add old vel centred hs test
  obtain ⟨z,hz,g⟩ := b j hj
  let I := l.letter hS P j
  obtain ⟨K,hK,k⟩ := window_segment I g hp hz
  obtain ⟨J,hJ,h⟩ := round_signed (F := fun t => I.flow.primitive t (α j))
    (l.positive j) hs hK k
  refine ⟨⟨J,hJ,fun R hR t ht p hp ht' => ?_⟩,
    ⟨J,hJ,fun R hR t ht => h R hR t (by rw [abs_of_nonneg ht.1]; exact ht.2)⟩⟩
  change size p (f (e.exp (t • i (v j)))) ≤ _
  rw [flow_value I add (vel j)]
  exact (h R hR t ht).le p hp ht'

end QINilpotent.PaperI.Returns
