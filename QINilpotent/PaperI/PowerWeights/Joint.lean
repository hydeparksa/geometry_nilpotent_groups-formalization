module

public import QINilpotent.PaperI.PowerWeights.Split
public import QINilpotent.PaperI.EstimatePerturb.Theorem

/-! Paper I §9, equation eq:joint and the half-letter equations. A common shift of all unknowns commutes with the fixed system. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure

variable {U Z ι κ τ : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup Z] [Module ℝ Z]
    {t : Triple U Z} (f : Flag.Frame t κ)
variable {x : ι → U} {w : ι → ℚ}
variable (b : Basis τ ℝ Z) [Fintype κ]
open Estimates.Perturb
variable {G L V Ω : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} [MeasurableSpace Ω]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ}
    (H : Stratified e δ i c) (v : Basis ι ℝ V) {μ : Measure Ω}
    [MeasurableSpace L] (ν : Measure L) (θ : ℝ)
    (u : Dual ℝ U →ₗ[ℝ] Estimates.Family e μ) (z : τ → Estimates.Family e μ)

def Joint (t : Triple U Z) (x : ι → U) (w : ι → ℚ) : Prop :=
  ∀ j k c, High (Square μ) ν
    (Estimates.D (stratifiedLaw H) (i (v k))
      (Estimates.D (stratifiedLaw H) (i (v j)) (atHeight 3 (z c))) +
    atHeight (3 - travel θ (w j) - travel θ (w k)) (u (slot t x (b.coord c) j k)))

def Halves (w : ι → ℚ) : Prop :=
  ∀ j k, w j = 1/2 → f.w k = 1 → High (Square μ) ν
    (Estimates.D (stratifiedLaw H) (i (v j)) (atHeight 1 (u (reading f k))))

omit [MeasurableSpace L] in
theorem principal_shift (d : ℝ) (U₀ : κ ⊕ τ → Estimates.Family e μ)
    (a : Test w f.w τ) :
    principalSystem f b H v x (A d U₀) a =
      atHeight d (principalSystem f b H v x U₀ a) := by
  cases a <;> simp only [principalSystem,A,combination,atHeight_sum,atHeight_add,atHeight_smul,
    atHeight_D]

variable [Finite ι] [Finite τ] [BorelSpace L] [IsAddHaarMeasure ν] [FiniteDimensional ℝ L]
    {θ u f H v ν}
    (h : Marks f x w)
include h

theorem Marks.solve_shift (half : Halves f H v ν u w) (d : ℝ) (hd : 0 ≤ d)
    (e₂ : ∀ j k c, High (Square μ) ν (atHeight d
      (principalSystem f b H v x (normalisedRows f θ u z) (.second (w := w) j k c)))) :
    Good ν (A d (normalisedRows f θ u z)) := by
  refine h.solve (b := b) (H := H) (v := v) fun r => ?_
  rw [principal_shift]
  cases r with
  | second j k c => exact e₂ j k c
  | kernel k =>
    rw [principalSystem,normalised_kernel]
    exact (High.zero (squareCosts μ) ν).atHeight hd
  | first j k hj hk =>
    apply High.atHeight _ hd
    change High (Square μ) ν (Estimates.D _ _ (atHeight (cost θ (f.w k)) (u (reading f k))))
    rw [hk,cost_full]
    exact half j k hj hk

end QINilpotent.PaperI.Powers
