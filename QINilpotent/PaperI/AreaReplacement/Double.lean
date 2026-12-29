module

public import QINilpotent.PaperI.AreaReplacement.Exchange

/-! Doubling a moving window adds the midpoint defect and a boundary term. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

noncomputable def Flow.layer (U : Flow μ) (A : ℝ → Hilbert μ) (r : ℝ) :=
  (2*r)⁻¹ • U.defect A r r

noncomputable def Flow.boundary (U : Flow μ) (A : ℝ → Hilbert μ) (r : ℝ) :=
  (2*r)⁻¹ • ∫ u in (0:ℝ)..r, U.defect A u r

variable {K : ℝ≥0∞ → ℝ} {γ d : ℝ} {U : Flow μ} {A : ℝ → Hilbert μ}

namespace AlmostAdditive
variable (h : AlmostAdditive U A γ K)
include h

theorem double {r : ℝ} (hr : 0 < r) (t : ℝ) :
    U.window A (2*r) t - U.primitive t (U.layer A r) =
      U.window A r t + (U.boundary A r - U.T t (U.boundary A r)) := by
  rw [Flow.window,Flow.window,Flow.layer,Flow.boundary,h.right hr.le hr.le,
    Flow.defect,U.primitive_smul,U.primitive_sub,U.primitive_sub,map_smul]
  have hp : 2*r ≠ 0 := by positivity
  apply smul_right_injective (Hilbert μ) hp
  change (2*r) • (_-_) = (2*r) • (_+_)
  rw [smul_sub,smul_inv_smul₀ hp,smul_inv_smul₀ hp,smul_add,smul_sub (2*r),
    smul_inv_smul₀ hp,smul_inv_smul₀ hp,mul_smul,smul_inv_smul₀ hr.ne',two_smul]
  simp only [map_sub,two_mul]
  have hh := U.exchange r t (A r)
  rw [show U.primitive t (U.T r (A r)) =
      U.primitive t (A r) - (U.primitive r (A r) - U.T t (U.primitive r (A r))) by
    rw [← hh,sub_sub_cancel]]
  abel

omit h in
theorem unit_window (t : ℝ) :
    U.window A 1 t - U.primitive t (A 1) = total A 1 - U.T t (total A 1) := by
  rw [Flow.window, inv_one, one_smul]
  abel

end AlmostAdditive

end QINilpotent.PaperI.Areas
