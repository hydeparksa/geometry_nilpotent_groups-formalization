module

public import QINilpotent.PaperI.ThresholdContact.Shear

/-! The second block of each shear gives a Lie automorphism. For the divergent example the possible linear extensions are precisely the one-parameter family fixing Y and Z. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric


namespace Threshold
namespace Contact
open Cuts Mark Examples.Heis
open scoped RealInnerProductSpace

theorem equivalence (l : Dual ℝ Plane) :
    let _ := ExpChart.lieRing C.smooth
    let _ := ExpChart.lieAlgebra C.smooth
    ∃ B : V ≃ₗ⁅ℝ⁆ V, ∀ v, B v = (v.1,shear l v) := by
  let _ := ExpChart.lieRing C.smooth
  let _ := ExpChart.lieAlgebra C.smooth
  intro _ _
  let f := O.p.prod (shear l)
  have he (v) : f v = (v.1,v.2 + l v.1) := rfl
  have hz : f Z = Z := by
    change ((0,0),1+l 0) = Z
    rw [l.map_zero,add_zero]
    rfl
  have hb (v w) : f (e.ad v w) = e.ad (f v) (f w) := by
    rw [Examples.Heis.bracket,Examples.Heis.bracket,map_smul,hz]
    rfl
  refine ⟨{ toLinearMap := f
            map_lie' := fun {v w} => hb v w
            invFun := fun v => (v.1,v.2 - l v.1)
            left_inv := ?_
            right_inv := ?_ },fun _ => rfl⟩
  · intro v
    change ((f v).1,(f v).2 - l (f v).1) = v
    simp [he]
  intro v
  change f (v.1,v.2 - l v.1) = v
  simp [he]

variable {q : ℕ → V →ₗ[ℝ] ℝ}

def Extended (q : ℕ → V →ₗ[ℝ] ℝ) (r : V →ₗ[ℝ] ℝ) :=
  ∃ L : Dual ℝ (ℕ → ℝ), Extends L ∧ ∀ v, L (fun j => q j v) = r v

theorem extended_iff
    (div : ¬∃ x, Tendsto (fun j => q j X) atTop (𝓝 x))
    (y : Tendsto (fun j => q j Y) atTop (𝓝 0))
    (z : Tendsto (fun j => q j Z) atTop (𝓝 1)) (r : V →ₗ[ℝ] ℝ) :
    Extended q r ↔ ∃ b : ℝ, r = shear (b • LinearMap.fst ℝ ℝ ℝ) := by
  have form (L : Dual ℝ (ℕ → ℝ)) (hL : Extends L) (v : V) :
      L (fun j => q j v) = shear ((L fun j => q j X) • LinearMap.fst ℝ ℝ ℝ) v := by
    have eq : (fun j => q j v) =
        v.1.1 • (fun j => q j X) + v.1.2 • (fun j => q j Y) + v.2 • (fun j => q j Z) :=
      funext fun _ => on_generators _ _
    rw [eq,map_add,map_add,map_smul,map_smul,map_smul,hL _ 0 y,hL _ 1 z]
    simp only [shear_apply,LinearMap.smul_apply,LinearMap.fst_apply,smul_eq_mul]
    ring
  constructor
  · rintro ⟨L,hL,h⟩
    exact ⟨_,LinearMap.ext fun v => (h v).symm.trans (form L hL v)⟩
  rintro ⟨b,rfl⟩
  obtain ⟨L,hL,hb⟩ := prescribe (u := fun j => q j X) div b
  exact ⟨L,hL,fun v => by rw [form L hL,hb]⟩

end Contact

end Threshold

end QINilpotent.PaperI
