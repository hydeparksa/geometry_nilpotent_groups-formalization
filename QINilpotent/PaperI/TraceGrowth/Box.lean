module

public import QINilpotent.PaperI.TraceGrowth.Increment

/-! A bounded word of compact segments controls the normalised potential, regardless of the choice of its additive constant. -/
@[expose] public section
namespace QINilpotent.PaperI.Traces
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Loops
variable {U : Type*} [AddCommGroup U] [Module ℝ U]
    {T : Triple U ℝ} {B : Submodule ℝ U} {x y : U}
    {X Y : Submodule ℝ (Dual ℝ U)} {C : Submodule ℝ (U →ₗ[ℝ] Dual ℝ U)}
variable {Ω G L : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {Z Z' : L} {S : Action G (Hilbert μ)}
    {R : Powers.Potential S T} {A A' : Coefficients Ω U}
    {σ : DyadicLaw G} {a b d u v s t : ℝ} {l k : Dual ℝ U}
variable [IsProbabilityMeasure μ] [IsTopologicalGroup G] {K : Set G}
    {f h : G → Hilbert μ}
variable {V κ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Fintype κ] [FiniteDimensional ℝ L]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {n : ℕ} (H : Stratified e δ i n)
    (v₀ : Basis κ ℝ V) {r : κ → ℝ} (b₀ : Letters σ e (fun j => i (v₀ j)) r)

variable (P : Spatial S) (hs : S.Strong)
    (bound : ∀ j, ∃ h : G → Hilbert μ, Continuous h ∧ BoxCost d (sample σ h) ∧
      ∀ g, HasDerivAt (fun t : ℝ => f (g * e.exp (t • i (v₀ j)))) (h g) 0)
    (hr : ∀ j, r j+d ≤ u)

include b₀ P hs bound hr

omit [FiniteDimensional ℝ L] in
theorem one_more (hK : IsCompact K) (h : CostOn K u (sample σ f)) :
    CostOn (K * steps e (fun j => i (v₀ j))) u (sample σ f) := by
  choose v hc hh hd using bound
  choose J hJ b using fun j => increment (b₀.letter hs P j) (hc j) (hd j) (hh j) (hr j) hK
  obtain ⟨M,hM,k⟩ := h
  have hh : Allowance (fun p => ∑ j, J j p) := Allowance.sum fun j _ => hJ j
  refine ⟨_,hM.add hh,?_⟩
  rintro n _ ⟨g,hg,y,hy,rfl⟩
  rcases hy with rfl | hy
  · dsimp only
    rw [mul_one]
    exact (k n g hg).mono fun p => mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (hh.nonneg _)) (by positivity)
  obtain ⟨j,t,ht,rfl⟩ := mem_iUnion.mp hy
  have h' := (k n g hg).add (b j n (g,t) ⟨hg,ht⟩)
  dsimp only at h'
  rw [add_sub_cancel] at h'
  refine h'.mono fun p => ?_
  rw [add_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun i => J i p)
    (fun i _ => (hJ i).nonneg _) (Finset.mem_univ _)) (by positivity))

include H
theorem potential_box (h1 : f 1 = 0) : BoxCost u (sample σ f) := by
  let K := steps e (fun j => i (v₀ j))
  have b (n : ℕ) : IsCompact (K^n) ∧ CostOn (K^n) u (sample σ f) := by
    induction n with
    | zero =>
      rw [pow_zero]
      refine ⟨isCompact_singleton,CostOn.zero.congr fun _ x hx => ?_⟩
      rw [sample,show x = 1 from hx,map_one,h1]
    | succ n ih =>
      rw [pow_succ]
      exact ⟨ih.1.mul compact_steps,one_more v₀ b₀ P hs bound hr ih.1 ih.2⟩
  intro B hB
  obtain ⟨n,hn⟩ := steps_compact_box H v₀ hB
  obtain ⟨I,hI,k⟩ := (b n).2
  exact ⟨_,hI,fun m x hx => k m x (hn hx)⟩

end QINilpotent.PaperI.Traces
