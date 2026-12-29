module

public import QINilpotent.PaperI.AreaAffine.Smooth
public import QINilpotent.PaperI.AreaSquare.Recurrence

/-! Adjacent-scale differences of the smoothing average. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

open Estimates Transfer PaperII.Weak Measure
open PaperII
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ}
    {ι : Type*} [Fintype ι] (H : Stratified e δ i c) (v : Basis ι ℝ V)
    {w : Family e μ} {φ : Kernel e}
variable {σ : DyadicLaw G} {S : Action G (Hilbert μ)} {f : G → Hilbert μ}
    {s u : ℝ} {a b : ℕ → Hilbert μ} {B : Set G}

noncomputable def normalised (σ : DyadicLaw G) (s : ℝ) (f : G → Hilbert μ)
    (n : ℕ) (g : G) := ((2^n:ℝ)^s)⁻¹ • sample σ f n g

omit [IsTopologicalGroup G] in
theorem normalised_cont (σ : DyadicLaw G) (s : ℝ) (hf : Continuous f) (n : ℕ) :
    Continuous (normalised σ s f n) :=
  (continuous_const (y := ((2^n:ℝ)^s)⁻¹)).smul (sample_cont σ hf n)

omit [IsTopologicalGroup G] in
theorem normalised_add (σ : DyadicLaw G) (s : ℝ) (hf : Scaling.Additive S f)
    (n : ℕ) (g y : G) :
    normalised σ s f n (g*y) = normalised σ s f n g + S.T (σ.act n g) (normalised σ s f n y) := by
  simp only [normalised,sample,map_mul,hf _ _,smul_add,map_smul]

variable [MeasurableSpace L] [BorelSpace L] {ρ : Measure L} [IsAddHaarMeasure ρ]
variable [MeasurableSpace G] [BorelSpace G] {ν : Measure G} [IsHaarMeasure ν]
    [IsAddHaarMeasure (ν.map e.exp.symm)]

omit [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L] [IsTopologicalGroup G]
    [IsAddHaarMeasure (ν.map e.exp.symm)] in
theorem normalised_pair (σ : DyadicLaw G) (s : ℝ) (hf : Continuous f) :
    paired (e := e) ν (normalised σ s f) (normalised_cont σ s hf) =
      atHeight s (paired ν (sample σ f) (sample_cont σ hf)) := by
  funext n
  apply LinearMap.ext
  intro ψ
  rw [atHeight_apply,paired,paired,pair_apply,pair_apply,← integral_smul]
  exact integral_congr_ae (ae_of_all _ fun _ => smul_comm _ _ _)

omit [IsTopologicalGroup G] [IsHaarMeasure ν] in
theorem normalised_dilate (σ : DyadicLaw G) (s : ℝ) (hf : Continuous f)
    (φ : Kernel e) (n : ℕ) [IsFiniteMeasureOnCompacts ν] :
    paired ν (normalised σ s f) (normalised_cont σ s hf) (n+1) (dilate σ (-1) φ) =
    ((2:ℝ)^s)⁻¹ • paired ν (normalised σ s f) (normalised_cont σ s hf) n φ := by
  refine (σ.expand_integral e (ν := ν) inferInstance (-1) (weight φ)
    (normalised σ s f (n+1))).trans ?_
  rw [paired,pair_apply,← integral_smul]
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  dsimp only [normalised,sample]
  rw [← σ.add,show ((n+1:ℕ) : ℤ) + -1 = n by omega,pow_succ,
    Real.mul_rpow (by positivity) (by positivity),mul_inv_rev,← smul_smul,weight_val,
    smul_comm (φ.val g)]

end QINilpotent.PaperI.Areas
