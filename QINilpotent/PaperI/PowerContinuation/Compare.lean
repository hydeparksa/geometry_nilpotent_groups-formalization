module

public import QINilpotent.PaperI.PowerContinuation.Later

/-! A change of the parameter by at most epsilon costs at most epsilon in each box exponent. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure

variable {U Z ι κ : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup Z] [Module ℝ Z]
    {t : Triple U Z} {x : ι → U} {w : ι → ℚ} [Fintype κ] {f : Flag.Frame t κ}
    {B : Submodule ℝ U} {θ φ γ ε : ℝ}
variable (h : Marks f x w) (hφ : φ ∈ Ioc (0:ℝ) 1) (he : 0 < ε) (small : 4*ε < φ)

include hφ
omit [Fintype κ] in
theorem ray_step (hθ : θ ∈ Ioc (0:ℝ) 1) (le : θ ≤ φ) (close : φ ≤ θ + ε) {s q : ℚ}
    (hs : s ∈ Icc (1/2:ℚ) 1) (hq : q ∈ Icc (1/2:ℚ) 1) :
    ray θ q s ≤ (cost φ s + ε) / travel φ q := by
  have ha := one_le_travel hθ.1.le hq.1
  have ha' := one_le_travel hφ.1.le hq.1
  have hc := cost_lower (show θ ∈ Icc (0:ℝ) 1 from ⟨hθ.1.le,hθ.2⟩) hs.1
  have h₁ : 0 ≤ ray θ q s := div_nonneg (by linarith) (by linarith)
  have h₂ : ray θ q s ≤ 1 :=
    (div_le_one (by linarith : 0 < travel θ q)).mpr ((cost_le hθ.1.le hs.2).trans ha)
  have h₃ : travel φ q ≤ travel θ q + ε/2 := by
    have e : (q:ℝ) ≤ 1 := by exact_mod_cast hq.2
    unfold travel
    nlinarith
  have h₄ : cost θ s ≤ cost φ s + ε/2 := by
    have e : ((1/2:ℚ):ℝ) ≤ (s:ℝ) := Rat.cast_le.mpr hs.1
    norm_num at e
    unfold cost
    nlinarith
  apply (le_div_iff₀ (by linarith : 0 < travel φ q)).mpr
  apply (mul_le_mul_of_nonneg_left h₃ h₁).trans
  rw [mul_add,show ray θ q s * travel θ q = cost θ s from div_mul_cancel₀ _ (by linarith)]
  nlinarith

end QINilpotent.PaperI.Powers
