module

public import QINilpotent.PaperI.AreaCritical.Vertical
public import QINilpotent.PaperI.AreaDoubled.Identity

/-! Pairing the product of an increment and a translated velocity. Scalar normalisation can be put on either factor. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open PaperII Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak
open Estimates Transfer Areas Measure
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {σ : DyadicLaw G} {S : Action G (Hilbert μ)}
    {Y Z : L} {a s : ℝ} {x : Hilbert μ} {f : G → Hilbert μ}
    {p d : ℕ → Hilbert μ}

variable [MeasurableSpace G] [BorelSpace G] {ν : Measure G} {S₀ : Action G (Hilbert μ)}
    {x₀ y y₀ : Hilbert μ} {g f₀ g₀ : G → Hilbert μ}
variable [IsProbabilityMeasure μ] [IsFiniteMeasureOnCompacts ν]

noncomputable def mixed (ν : Measure G) [IsFiniteMeasureOnCompacts ν] (σ : DyadicLaw G)
    (P : Spatial S) (hs : S.Strong) (r : ∀ n, Regular (sample σ f n))
    (hx : All x) : Family e μ :=
  withShifts ν σ P hs (sample σ f) r (fun _ => x) (fun _ => hx)

variable (P : Spatial S) (hs : S.Strong) (r : ∀ n, Regular (sample σ f n))
    (r₀ : ∀ n, Regular (sample σ f₀ n)) (hx : All x)

theorem mixed_sub (hr : ∀ n, Regular (sample σ (f - f₀) n)) :
    mixed (e := e) ν σ P hs hr hx =
      mixed ν σ P hs r hx - mixed ν σ P hs r₀ hx := by
  unfold mixed withShifts
  rw [← paired_sub]
  apply paired_congr
  intro n g
  have ht := (shifted_regular σ P hs hx n).all g
  rw [product_comm,product_comm (sample σ f n g),product_comm (sample σ f₀ n g)]
  exact product_sub ht ((r n).all g) ((r₀ n).all g)

theorem pair_scaled {F U : G → Hilbert μ} (hF : Regular F) (hU : Regular U)
    (b : ℝ) (φ : Kernel e) :
    pair ν _ (hF.product (hU.smul (continuous_const (y := b)))).continuous φ =
      b • pair ν _ (hF.product hU).continuous φ := by
  rw [pair_apply,pair_apply,← integral_smul]
  apply integral_congr_ae
  exact Eventually.of_forall fun g => by
    dsimp only
    rw [product_smul (hF.all g) (hU.all g),smul_comm]

theorem mixed_normal (rh : ∀ n, Regular (normalised σ s f n)) :
    atHeight s (mixed (e := e) ν σ P hs r hx) =
      withShifts ν σ P hs (normalised σ s f) rh (fun _ => x) (fun _ => hx) := by
  funext n
  apply LinearMap.ext
  intro φ
  rw [atHeight_apply,mixed,withShifts,withShifts,paired,paired,pair_apply,pair_apply,
    ← integral_smul]
  apply integral_congr_ae
  refine Eventually.of_forall fun g => ?_
  have ht := (shifted_regular σ P hs hx n).all g
  dsimp only
  rw [normalised,product_comm (_ • _),product_smul ht ((r n).all g),product_comm _ (sample σ f n g),
    smul_comm]

end QINilpotent.PaperI.Areas
