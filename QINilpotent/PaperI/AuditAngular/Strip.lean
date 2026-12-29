module

public import QINilpotent.PaperI.AuditAngular.Modified

/-! The modified cuts give the original central coordinate at every index, with inverse norm at most j on the nonconstant periodic part. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Strips
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open Heis Real
open Threshold (radius)
open Threshold.Strips (Law)
open scoped RealInnerProductSpace ENNReal Pointwise

variable (A : Law R)

theorem clipped_pair (j k : ℕ) (u v w : Hilbert A.μ)
    (hu : A.S.T (e.exp ((2*π*R k) • X)) u = u) (d : A.S.HasD e X v w) :
    ⟪(clipped A j).P u,w⟫ = if R k ≤ (j:ℝ) then ⟪u,w⟫ else 0 := by
  have hm := A.projected_mode k hu
  rw [A.pair _ u d]
  simp only [(widths k j).1]
  split
  · rename_i h
    have hx : (A.modes k).W ≤ (clipped A j).W := fun _ hz =>
      ⟨A.sharp_retain ge ((widths k j).2 h) hz,A.allow ge irr h hz⟩
    rw [Space.eq _ (hx hm),Space.symm,Space.eq _ (A.derivative_mem d)]
  rename_i h
  have ho : (clipped A j).W ≤ (A.modes k).Wᗮ := inf_le_right.trans (A.exclude (not_lt.mp h))
  rw [(clipped A j).kill (Threshold.Step.flip ho hm),inner_zero_left]

theorem clipped_inverse (j : ℕ) (hj : 1 ≤ j) (u v : Hilbert A.μ)
    (hx : u ∈ (A.flag.M 1).W) (d : A.S.HasD e X u v) :
    ‖(clipped A j).P u‖ ≤ (j:ℝ) * ‖v‖ := by
  have h := Angular.flag_inverse A.flag A.strong j 1 hx d
  rw [radius_eq hj] at h
  exact (le_of_eq (congrArg norm (Threshold.nested (clipped_sub A j) u).symm)).trans
    ((Threshold.proj_norm (clipped A j) ((A.standard j).P u)).trans h)

theorem clipped_reflect (j : ℕ) (u : Hilbert A.μ) :
    (clipped A j).P (A.J u) = A.J ((clipped A j).P u) := by
  rw [clipped_proj,clipped_proj,A.J_proj _ (A.J_allowed _),A.J_standard]

namespace Pattern
variable (P : Pattern)

theorem clipped_mark (j : ℕ) (z : Values Plane (Hilbert P.L.μ))
    (h : Plain e (clipped P.L j) (P.change.original O) z) : P.q z = O.q := by
  have hh : P.T.Covered (clipped P.L j) := ⟨j,clipped_sub P.L j⟩
  have hx : P.q z X = 0 := by
    apply tendsto_nhds_unique (P.finite hh h X rfl)
    have he (i k : ℕ) : ⟪(clipped P.L j).P (P.profile.displacement i π₁),
        P.profile.velocity k X π₂⟫ = 0 := by
      rw [clipped_pair P.L j i _ _ _ (P.periodic i π₁) (P.diff k X π₂),P.unprojected,ite_self]
    simp [he]
  have hv := P.on_Y hh h (P.L.parity _ (clipped_reflect _ _))
  apply LinearMap.ext
  intro v
  rw [Threshold.Contact.on_generators,hx,hv,P.on_Z]
  change _ = v.2
  ring

end Pattern

end QINilpotent.PaperI.Examples.Strips
