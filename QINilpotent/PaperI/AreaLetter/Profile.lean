module

public import QINilpotent.PaperI.AreaWeak.Theorem
public import QINilpotent.PaperI.ListDilation.Action

/-! Pass from a primitive in physical time to the weak cost on the unit box. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

open Estimates Transfer PaperII.Weak Measure

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {X : L}
    {a d u v w r s l m : ℝ} {S : Action G (Hilbert μ)} {σ : DyadicLaw G}
    {x y z : Hilbert μ} {f k : G → Hilbert μ}

theorem LineCost.of_profile {F : ℕ → G → Hilbert μ} {A : ℕ → G → ℝ → Hilbert μ}
    (eq : ∀ (n : ℕ) (g : G) (t : ℝ), F n (g * e.exp (t • X)) = A n g ((2^n:ℝ)^a*t))
    (h : ∀ B : Set G, IsCompact B → CostOn (B ×ˢ Icc (0:ℝ) 1) d
      (fun n p => total (A n p.1) ((2^n:ℝ)^a*p.2))) : LineCost e X (d-a) F := by
  intro B hB
  refine ((h B hB).power (-a)).congr (fun n p _ => ?_)
  rw [Real.rpow_neg (by positivity)]
  simp only [total,along,eq]
  rw [intervalIntegral.integral_comp_mul_left (A n p.1) (by positivity),mul_zero]

omit [Group G] in
theorem BoxCost.regular [IsProbabilityMeasure μ] [LocallyCompactSpace G]
    {F : ℕ → G → Hilbert μ} (h : BoxCost d F) (hf : ∀ n, Continuous (F n)) (n : ℕ) :
    Regular (F n) := by
  refine .of_continuous (hf n) fun g => ?_
  obtain ⟨B,hc,hB⟩ := exists_compact_mem_nhds g
  obtain ⟨K,_,b⟩ := h B hc
  exact ⟨_,(show ∀ᶠ y in 𝓝 g, y ∈ B from hB).mono fun g hg => b n g hg⟩

noncomputable def sample (σ : DyadicLaw G) (f : G → Hilbert μ) (n : ℕ) (g : G) :=
  f (σ.act n g)

noncomputable def shifted (σ : DyadicLaw G) (S : Action G (Hilbert μ))
    (x : Hilbert μ) (n : ℕ) (g : G) :=
  S.T (σ.act n g) x

theorem sample_cont (σ : DyadicLaw G) (hf : Continuous f) (n : ℕ) :
    Continuous (sample σ f n) := hf.comp (σ.cont _)

theorem shifted_cont (σ : DyadicLaw G) (hs : S.Strong) (x : Hilbert μ) (n : ℕ) :
    Continuous (shifted σ S x n) := (hs x).comp (σ.cont _)

theorem shifted_cost (σ : DyadicLaw G) (P : Spatial S) (hx : PolyMoments μ x) :
    BoxCost 0 (shifted σ S x) :=
  fun B _ => (CostOn.fixed hx B).shift P (fun n g => σ.act n g)

theorem shifted_regular [IsProbabilityMeasure μ] (σ : DyadicLaw G)
    (P : Spatial S) (hs : S.Strong) (hx : All x) (n : ℕ) : Regular (shifted σ S x n) :=
  .of_continuous (shifted_cont σ hs x n) fun _ => ⟨fun p => size p x, Eventually.of_forall
    fun _ => ⟨P.all _ hx,fun p _ _ => (P.size_eq _ _ p).le⟩⟩

end QINilpotent.PaperI.Areas
