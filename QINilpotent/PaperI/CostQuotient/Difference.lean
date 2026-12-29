module

public import QINilpotent.PaperI.CostQuotient.Interpolation

/-! At the critical power a smaller second difference forces a smaller first difference. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {G : Type*} [Group G] {S : Action G (Hilbert μ)}
    (T : Spatial S) {h a : ℝ} {x y : ℝ → Hilbert μ} {g : ℝ → G}

noncomputable def moments (x : ℝ → Hilbert μ) := fun r p => size p (x r)

noncomputable def translate (S : Action G (Hilbert μ)) (g : ℝ → G) :
    (ℝ → Hilbert μ) →ₗ[ℝ] (ℝ → Hilbert μ) where
  toFun x r := S.T (g r) (x r)
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' c x := funext fun r => map_smul (S.T (g r)) c (x r)

theorem translate_apply (r : ℝ) : translate S g x r = S.T (g r) (x r) := rfl

include T in
theorem smaller_difference (hx : ∀ r, All (x r)) (b : Cost h (moments x))
    (v : ℝ → Hilbert μ) (hv : v = translate S g x - x)
    (k : Below h (moments (translate S g v - v))) : Below h (moments v) := by
  obtain ⟨a,ha,hk⟩ := k
  let δ := (h-a)/2
  have hd : 0 < δ := by unfold δ; linarith
  have hd' : a+(δ+δ) < h+δ := by unfold δ; linarith
  apply Below.cancel (b := δ)
  refine ((b.scale (by norm_num : (0:ℝ) ≤ 2)).below (by linarith : h < h+δ) |>.add
    (((hk.power (δ+δ)).scale (by norm_num : (0:ℝ) ≤ 4)).below hd')).mono ?_
  intro r hr p hp ht
  rw [Real.rpow_add (by linarith : 0 < r),← sq,← mul_assoc 4]
  subst v
  exact T.difference_scale (g r) (hx r) (le_trans (by norm_num) hp) ht
    (Real.one_le_rpow hr hd.le)

end QINilpotent.PaperI.Scaling
