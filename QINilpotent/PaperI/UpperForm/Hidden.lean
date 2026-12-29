module

public import QINilpotent.PaperI.UpperForm.Clean

/-! The entire common kernel may serve as the shorter auxiliary list. Its orthogonal to the first residual stage serves as the longer one. -/
@[expose] public section
namespace QINilpotent.PaperI.Upper
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Ordered
open scoped RealInnerProductSpace

variable {U : Type*} [AddCommGroup U] [Module ℝ U]
    {F : Submodule ℝ U → Submodule ℝ U} {S : Submodule ℝ U} {τ : U →ₗ[ℝ] Dual ℝ U}
variable {C J : Submodule ℝ U} {l : Dual ℝ U}
variable {K : Submodule ℝ U} (skew : ∀ x y, τ x y = -τ y x)
    (le : K ≤ C) (iso : K ≤ orth τ K)

def plus (τ : U →ₗ[ℝ] Dual ℝ U) (C K : Submodule ℝ U) := C ⊓ orth τ K

noncomputable def project (τ : U →ₗ[ℝ] Dual ℝ U) (C J : Submodule ℝ U) :=
  outside (C ⊓ orth τ J)

include le iso in
theorem double_isotropic : C ⊓ orth τ (plus τ C K) ≤ plus τ C K :=
  inf_le_inf_left _ (orth_mono (le_inf le iso))

include le iso skew in
theorem hidden_pair (x y : U) :
    let Q := project τ C (plus τ C K)
    let P := project τ C C
    τ x y = τ (Q x) (P y) + τ (P x) (Q y) - τ (Q x) (Q y) +
      τ (x - P x) y - τ (y - P y) x := by
  intro Q P
  have dx : x - Q x ∈ C ⊓ orth τ (plus τ C K) := inside _ _
  have dy : y - Q y ∈ C ⊓ orth τ (plus τ C K) := inside _ _
  have hx : x - P x ∈ C ⊓ orth τ C := inside _ _
  have hy : y - P y ∈ C ⊓ orth τ C := inside _ _
  have step : C ⊓ orth τ C ≤ C ⊓ orth τ (plus τ C K) :=
    inf_le_inf_left _ (orth_mono inf_le_left)
  have ex := (C ⊓ orth τ (plus τ C K)).sub_mem dx (step hx)
  have ey := (C ⊓ orth τ (plus τ C K)).sub_mem dy (step hy)
  have h := mem_orth.mp ex.2 _ (double_isotropic le iso ey)
  have k := mem_orth.mp hx.2 _ hy.1
  rw [skew (y-P y)]
  simp only [map_sub,LinearMap.sub_apply] at h k ⊢
  linear_combination h - k

end QINilpotent.PaperI.Upper
