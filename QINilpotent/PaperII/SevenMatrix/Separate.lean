module

public import QINilpotent.PaperII.SevenMatrix.Split

/-! The scalar on the highest line propagates to all seven lines. Skewness on the central weight forces it to vanish. -/
@[expose] public section
namespace QINilpotent.PaperII.Seven
open Module Set
open Images
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {A : End ℝ U} {K : W}
    (l : ∀ i, ⁅diag (lower i),K⁆ = 0) (r : ∀ i, ⁅diag (upper i),K⁆ = 0)

include l r

theorem scalar : ∃ t : ℝ, ∀ u : U, K.val (0,u) = (0,t • u) := by
  obtain ⟨t,a⟩ := highest_line l r
  let j := LinearMap.inr ℝ ℝ U
  let P := (K.val.comp j - j.comp (t • LinearMap.id)).ker
  have mem (u : U) : u ∈ P ↔ K.val (0,u) = (0,t • u) := sub_eq_zero
  have m : ∀ u, u ∈ P := by
    refine spans P ((mem top).mpr a) ?_
    intro i u h
    apply (mem _).mpr
    change K.val (0,F i u) = (0,t • F i u)
    have e := commute (l i) (0,u)
    rw [(mem u).mp h] at e
    simpa using e.symm
  exact ⟨t,fun u => (mem u).mp (m u)⟩

theorem separate : K = 0 := by
  obtain ⟨t,a⟩ := scalar l r
  have k := skew K (0,centre) (0,centre)
  rw [a] at k
  simp [wide_apply,central_value] at k
  have e : t = 0 := by linarith
  apply Subtype.ext
  apply LinearMap.ext
  rintro ⟨s,u⟩
  change K.val (s,u) = 0
  rw [show (s,u) = s • ((1,0) : S) + (0,u) by simp]
  rw [map_add,map_smul,line l r,a,e,zero_smul,smul_zero,zero_add]
  rfl

end QINilpotent.PaperII.Seven
