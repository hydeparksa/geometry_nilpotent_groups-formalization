module

public import QINilpotent.PaperI.KernelJoint.Target
public import QINilpotent.PaperI.InnerScaling.Second

/-! Restriction identifies the second term with the intrinsic derived
ideal. Bracketing twice more bounds the fourth intrinsic term by the
ambient image of the fourth ideal. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set Module Filter Topology


namespace Kernels
open Scaling Mark Detection LieSubmodule

variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    {m : ℕ} (D : CentralFiltration d m) {K : Subgroup H}

theorem series_step :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I J : LieIdeal ℝ M) (mK : d.matches K I.toSubmodule) (n : ℕ),
      (∀ y ∈ series (restrict D mK) n, y.val ∈ J) →
      ∀ y ∈ series (restrict D mK) (n+1), y.val ∈ ⁅I,J⁆ := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  intro _ _ I J mK n h
  change series (restrict D mK) (n+1) ≤
    (⁅I,J⁆ : LieIdeal ℝ M).toSubmodule.comap I.toSubmodule.subtype
  rw [series_succ]
  apply Submodule.span_le.mpr
  rintro _ ⟨x,y,hy,rfl⟩
  change ((mK.restrict D.smooth).ad x y).val ∈ ⁅I,J⁆
  rw [mK.restrict_ad]
  exact lie_mem_lie (show x.val ∈ I from x.property) (h _ hy)

theorem series_stop :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (mK : d.matches K I.toSubmodule),
      fourth I = ⊥ → series (restrict D mK) 3 ≤ ⊥ := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  intro _ _ I mK stop y hy
  have two : ∀ z ∈ series (restrict D mK) 1, z.val ∈ second I := by
    intro z hz
    have h := (restrict_second D mK z).mp hz
    rwa [derived_eq D I] at h
  have three := series_step D I (second I) mK 1 two
  have four : y.val ∈ fourth I := series_step D I (third I) mK 2 three y hy
  rw [stop,LieSubmodule.mem_bot] at four
  exact (Submodule.mem_bot ℝ).mpr (Subtype.ext four)

end Kernels

end QINilpotent.PaperI
