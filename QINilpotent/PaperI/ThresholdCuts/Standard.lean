module

public import QINilpotent.PaperI.ThresholdStrips.Law
public import QINilpotent.PaperI.ThresholdFlag.Heis
public import QINilpotent.PaperI.ThresholdFlag.Common

/-! The standard flag in the strip model. The centre acts trivially, so its first nontrivial summand is the orthogonal complement of the X-fixed vectors. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric


namespace Threshold.Strips.Law
open Cuts Mark Examples.Heis
open scoped RealInnerProductSpace ENNReal
variable {R : ℕ → ℝ} (L : Law R)

noncomputable def flag : Flag e L.S (Fin 3) :=
  Heis.flag e L.S X Y Z central (fun g h => ⟨_, commutator g h⟩) spans

noncomputable def standard := L.flag.cuts L.strong

theorem common : Common e L.standard := L.flag.common L.strong Examples.Heis.C

theorem z_fixed (u : Hilbert L.μ) : Step.Fixed e L.S Z u := by
  intro t
  apply Lp.ext
  refine (L.acts _ _).trans ?_
  have eq : L.shift (e.exp (t • Z)) = id := by
    rw [expZ,L.plane ⟨0,0,t⟩ 1 rfl rfl]
    exact funext L.one
  rw [eq]
  exact ae_eq_refl _

theorem swap (g h : H) (u : Hilbert L.μ) : L.S.T g (L.S.T h u) = L.S.T h (L.S.T g u) := by
  rw [← L.S.mul,← L.S.mul]
  apply Lp.ext
  have he : L.shift (g*h) = L.shift (h*g) := L.plane _ _ (by simp [add_comm]) (by simp [add_comm])
  exact (L.acts _ _).trans (by rw [he]; exact (L.acts _ _).symm)

theorem one_mem (x : Hilbert L.μ) :
    x ∈ (L.flag.M 1).W ↔ ∀ y, Step.Fixed e L.S X y → ⟪y,x⟫ = 0 := by
  rw [flag,Heis.mem_one]
  exact ⟨fun h y => h.2 _ (L.z_fixed y),fun h => ⟨L.z_fixed x,fun y _ => h y⟩⟩

theorem two_mem (x : Hilbert L.μ) :
    x ∈ (L.flag.M 2).W ↔ Step.Fixed e L.S X x ∧ x ∈ (Space.fixed L.S ⊤).Wᗮ := by
  rw [flag,Heis.mem_two]
  exact and_iff_right (L.z_fixed x)

theorem zero_mem {x : Hilbert L.μ} (h : x ∈ (L.flag.M 0).W) : x = 0 := by
  rw [flag,Heis.mem_zero] at h
  exact inner_self_eq_zero.mp (h x (L.z_fixed x))

end Threshold.Strips.Law

end QINilpotent.PaperI
