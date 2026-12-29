module

public import QINilpotent.PaperI.FreeThree.Chart

/-! The upper central series, indexed backwards, is a central
filtration of length three. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry.Free
open Module
open scoped ContDiff

namespace Three
variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] (B : Three L)

def centre : ℕ → Submodule ℝ L
  | 0 => ⊥
  | n+1 => ⨅ x, (centre n).comap (B.br x)

theorem centre_mono : Monotone B.centre := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => rw [centre]; exact bot_le
  | succ n ih =>
    conv_lhs => rw [centre]
    conv_rhs => rw [centre]
    exact iInf_mono fun _ => Submodule.comap_mono ih

variable [FiniteDimensional ℝ L]

noncomputable def central : CentralFiltration B.chart 3 where
  smooth := B.smooth
  stage n := B.centre (3-n)
  start := by
    apply top_unique
    intro w _
    simp only [Nat.sub_zero,centre,Submodule.mem_iInf,Submodule.mem_comap,
      Submodule.mem_bot]
    exact fun z y x => B.stop x y z w
  stop := rfl
  nested _ _ h := B.centre_mono (Nat.sub_le_sub_left h _)
  lower := by
    intro x p y hy
    rw [B.ad]
    change y ∈ B.centre (3-p) at hy
    by_cases h : p < 3
    · rw [show 3-p = (3-(p+1))+1 by omega,centre] at hy
      rw [Submodule.mem_iInf] at hy
      exact hy x
    · rw [Nat.sub_eq_zero_of_le (le_of_not_gt h),centre,Submodule.mem_bot] at hy
      rw [hy,map_zero]
      exact Submodule.zero_mem _

end Three

end QINilpotent.PaperI.Geometry.Free
