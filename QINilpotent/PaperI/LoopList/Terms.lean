module

public import QINilpotent.PaperI.LoopList.Pairing

/-! Decomposition of the linear weak term into the full first area, the two second-coordinate contributions and the first marking. -/
@[expose] public section
namespace QINilpotent.PaperI.Loops
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
variable {M U : Type*} [LieRing M] [LieAlgebra ℝ M] [AddCommGroup U] [Module ℝ U]
    {I : LieIdeal ℝ M} (V : Piece I (second I) U) (p : Dual ℝ M)
    (kill : ∀ a ∈ fourth I, p a = 0)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

include kill in
theorem split_terms {Y : M} (hY : Y ∈ I) {Z : Ω → M} (hZ : ∀ᵐ ω ∂μ, Z ω ∈ I) :
    SplitLinear μ (tensor V p) (coefficients V p Y Z) (reader V p Y) (tau V p) := by
  filter_upwards [hZ] with ω hw
  refine ⟨psi V p (remainder V Y (Z ω)),fun _ => rfl,
    fun _ hx => psi_kill V p kill (remainder_mem V hY hw) hx,?_⟩
  intro x
  let f := delta V Y (Z ω)
  let q := secondRow V p x
  change q (Z ω - (1/2 : ℝ) • V.s f) = q (V.s (V.p Y)) + q (V.s f) / 2 +
    q (Y - V.s (V.p Y)) + q (Z ω - Y - V.s f)
  simp only [map_sub,map_smul,smul_eq_mul]
  ring

theorem SplitLinear.expand {T : Triple U ℝ} {A : Coefficients Ω U} {y : Dual ℝ U}
    {τ : U →ₗ[ℝ] Dual ℝ U} (h : SplitLinear μ T A y τ)
    {ι : Type*} [Fintype ι] (c : Coordinates T ι) :
    ∀ᵐ ω ∂μ, ∀ x, A.l ω x = τ x A.i + τ x (A.v ω)/2 + y x +
      ∑ i, c.r i x * A.lower (c.e i) ω := by
  filter_upwards [h] with ω hw
  obtain ⟨l,hl,hk,he⟩ := hw
  intro x
  simp_rw [hl,he x,c.expand l (fun _ hx => hk _ (T.common_le_first hx)) x]

end QINilpotent.PaperI.Loops
