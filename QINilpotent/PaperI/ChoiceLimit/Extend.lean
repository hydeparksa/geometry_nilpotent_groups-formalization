module

public import QINilpotent.PaperI.ChoiceDetection.Bounded
public import QINilpotent.PaperI.CommonLimit

/-! The only constraints on an algebraic extension of the limit come from convergent combinations. -/
@[expose] public section
namespace QINilpotent.PaperI.Choices
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace

variable {W : Type*} [AddCommGroup W] [Module ℝ W]

theorem factor (f : W →ₗ[ℝ] (ℕ → ℝ)) (g : Dual ℝ W) (h : f.ker ≤ g.ker) :
    ∃ Λ : Dual ℝ (ℕ → ℝ), ∀ v, Λ (f v) = g v := by
  obtain ⟨r,s⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨Λ,d⟩ := (g.comp r).exists_extend
  refine ⟨Λ,fun v => ?_⟩
  have eq : f (r (f.rangeRestrict v)) = f v := congrArg Subtype.val
    (LinearMap.congr_fun s (f.rangeRestrict v))
  have a : r (f.rangeRestrict v) - v ∈ f.ker :=
    LinearMap.mem_ker.mpr (by rw [map_sub,eq,sub_self])
  have b := LinearMap.mem_ker.mp (h a)
  rw [map_sub,sub_eq_zero] at b
  exact (LinearMap.congr_fun d (f.rangeRestrict v)).trans b

def Extends (Λ : Dual ℝ (ℕ → ℝ)) : Prop :=
  ∀ u a, Tendsto u atTop (𝓝 a) → Λ u = a

theorem prescribe (z : ℕ → W) (y : W)
    (h : ∀ l : Dual ℝ W, ∀ b, Tendsto (fun n => l (z n)) atTop (𝓝 b) → l y = b) :
    ∃ Λ : Dual ℝ (ℕ → ℝ), Extends Λ ∧ ∀ l : Dual ℝ W, Λ (fun n => l (z n)) = l y := by
  let f := converging.subtype.coprod (pull z)
  let g := ordinaryLimit.coprod (Dual.eval ℝ W y)
  have ker : f.ker ≤ g.ker := by
    rintro ⟨u,l⟩ hu
    change (u : ℕ → ℝ) + pull z l = 0 at hu
    have e : pull z l = -(u : ℕ → ℝ) := eq_neg_of_add_eq_zero_right hu
    have t : Tendsto (u : ℕ → ℝ) atTop (𝓝 (ordinaryLimit u)) := Classical.choose_spec u.property
    change ordinaryLimit u + l y = 0
    rw [h l _ (show Tendsto (pull z l) atTop (𝓝 (-ordinaryLimit u)) by
      rw [e]; exact t.neg),add_neg_cancel]
  obtain ⟨Λ,d⟩ := factor f g ker
  have agree (u : converging) (l : Dual ℝ W) :
      Λ ((u : ℕ → ℝ) + pull z l) = ordinaryLimit u + l y := d (u,l)
  refine ⟨Λ,fun v a hv => ?_,fun l => ?_⟩
  · have eq := agree ⟨v,a,hv⟩ 0
    rw [map_zero,add_zero,LinearMap.zero_apply,add_zero] at eq
    exact eq.trans (tendsto_nhds_unique (Classical.choose_spec
      (show converging from ⟨v,a,hv⟩).property) hv)
  · change Λ (pull z l) = l y
    simpa only [Submodule.coe_zero,zero_add,map_zero] using agree 0 l

end QINilpotent.PaperI.Choices
