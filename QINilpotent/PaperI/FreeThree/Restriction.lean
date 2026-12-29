module

public import QINilpotent.PaperI.FreeThree.Third

/-! A linear reading is determined on degree three by its values
on triple brackets. Its values elsewhere will play no role. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry.Free
open Module PaperII
open scoped ContDiff

namespace Model
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {c : ℕ} (F : Model V c)
variable {Z : Type*} [AddCommGroup Z] [Module ℝ Z]

theorem eq_on_third {q r : F.L →ₗ[ℝ] Z}
    (h : ∀ u v w, q (F.H.tensor.T u v w) = r (F.H.tensor.T u v w))
    {x : F.L} (hx : x ∈ stratum F.e F.i 2) : q x = r x := by
  have incl : stratum F.e F.i 2 ≤ LinearMap.ker (q-r) := by
    rw [stratum]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨u,y,hy,rfl⟩
    have le : stratum F.e F.i 1 ≤
        LinearMap.ker ((q-r).comp (F.e.ad (F.i u)).toLinearMap) := by
      rw [stratum]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨v,z,hz,rfl⟩
      rw [stratum] at hz
      obtain ⟨w,rfl⟩ := hz
      exact sub_eq_zero.mpr (h u v w)
    exact le hy
  exact sub_eq_zero.mp (incl hx)

theorem third_zero [FiniteDimensional ℝ V] (hc : 3 ≤ c) {τ : Triple V Z} (h : τ.T = 0)
    {x : F.L} (hx : x ∈ stratum F.e F.i 2) : F.third hc τ x = 0 := by
  refine F.eq_on_third (r := 0) ?_ hx
  intro u v w
  rw [F.third_tensor,h]
  rfl

end Model

end QINilpotent.PaperI.Geometry.Free
