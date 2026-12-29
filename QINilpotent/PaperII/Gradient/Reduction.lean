module

public import QINilpotent.PaperII.Gradient.Limits

/-! The kernel identity used for the projected gradient. Apply the
word identities to the difference of the two kernels first. Differentiate
only afterwards, so that each resulting kernel has integral zero. -/
@[expose] public section
namespace QINilpotent.PaperII
open Module MeasureTheory Measure Weak Filter Topology Set Metric
open scoped RealInnerProductSpace ContDiff

namespace OrthogonalAction

variable {G E : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (ρ : OrthogonalAction G E)
variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]
    [IsTopologicalGroup G] [IsInvInvariant μ] [SecondCountableTopology G]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D : Dilations G} {i : V →ₗ[ℝ] L} {c : ℕ} (H : Stratified e D i c)
    [FiniteDimensional ℝ L]
variable {τ : Type*} [Fintype τ] {u w : E} {W : τ → E} {φ : Kernel e} {ψ : τ → Kernel e}

def Reduces (D : Dilations G) (φ : Kernel e) (u : E) (ψ : τ → Kernel e) (W : τ → E) : Prop :=
  ∀ j : ℤ, (ρ.dyadic D j).average μ φ u =
    (2 : ℝ)^j • ∑ b, (ρ.dyadic D j).average μ (ψ b) (W b)

noncomputable def piece (D : Dilations G) (φ : Kernel e) :=
  φ - Weak.rescale D (by norm_num : (0 : ℝ) < 2) φ

omit [CompleteSpace E] [IsInvInvariant μ] [SecondCountableTopology G] in
include H in
theorem piece_average [MeasurableSpace L] [BorelSpace L] (φ : Kernel e) (u : E) (j : ℤ) :
    (ρ.dyadic D j).average μ (piece D φ) u =
      (ρ.dyadic D j).average μ φ u - (ρ.dyadic D (j+1)).average μ φ u := by
  rw [piece,map_sub]
  change (ρ.dyadic D j).average μ φ u -
    (ρ.dyadic D j).average μ (Weak.rescale D (by norm_num : (0 : ℝ) < 2) φ) u = _
  congr 1
  rw [avg,integral_rescale_group H μ _ φ (fun y => (ρ.dyadic D j).act y u),avg]
  simp only [dyadic,scale_act,H.generates.multiply (zpow_pos (by norm_num : (0 : ℝ) < 2) j)
    (by norm_num : (0 : ℝ) < 2),zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),zpow_one]

noncomputable def blockDerivative (x : V) (φ : Kernel e) (u : E) (j : ℤ) :=
  ((2 : ℝ)^j)⁻¹ • (ρ.dyadic D j).average μ (diff (stratifiedLaw H) (i x) φ) u

omit [FiniteDimensional ℝ L] in
theorem dyadic_deriv (x : V) (φ : Kernel e) (u : E) (j : ℤ) :
    ρ.OrbitDeriv e (i x) ((ρ.dyadic D j).average μ φ u) (ρ.blockDerivative μ H x φ u j) := by
  apply OrbitDeriv.unscale H (zpow_pos (by norm_num : (0 : ℝ) < 2) j)
  have d := (ρ.dyadic D j).deriv_avg μ (stratifiedLaw H) φ u (i x) 0
  rw [zero_smul,e.zero,OrthogonalAction.one] at d
  exact d

theorem Reduces.step [MeasurableSpace L] [BorelSpace L] (x : V)
    (h : ρ.Reduces μ D (piece D φ) u ψ W) (j : ℤ) :
    ρ.blockDerivative μ H x φ u j - ρ.blockDerivative μ H x φ u (j+1) =
      ∑ b, (ρ.dyadic D j).average μ (diff (stratifiedLaw H) (i x) (ψ b)) (W b) := by
  have d := (ρ.dyadic_deriv μ H x φ u j).sub (ρ.dyadic_deriv μ H x φ u (j+1))
  rw [← ρ.piece_average μ H,h j] at d
  apply d.unique
  have dr := (OrbitDeriv.sum (s := Finset.univ)
    (fun b _ => ρ.dyadic_deriv μ H x (ψ b) (W b) j)).smul ((2 : ℝ)^j)
  simpa only [blockDerivative,← Finset.smul_sum,smul_inv_smul₀
    (by positivity : (2 : ℝ)^j ≠ 0)] using dr

end OrthogonalAction
end QINilpotent.PaperII
