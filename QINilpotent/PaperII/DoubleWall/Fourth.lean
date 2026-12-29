module

public import QINilpotent.PaperII.DoubleWall.Triple

/-! Paper II §12. In the presence of a fourth orthogonal
unit the Clifford line through u is the whole short space.
Indeed the product identity would hold on its complement,
whereas the fourth generator reverses its sign. -/
@[expose] public section
namespace QINilpotent.PaperII.DoubleWall
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open NormedSpace
open Edge

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}
    {J I S : Set (T →ₗ[ℝ] ℝ)} {H : T}
    {P Q : Submodule ℝ (V →L[ℝ] V)}
variable {C W : V →L[ℝ] V}

structure Fourth (G : Subgroup (V ≃ₗ[ℝ] V)) (α : T →ₗ[ℝ] ℝ)
    (A B C W : V →L[ℝ] V) : Prop where
  w : UnitLowering G (α+α) W
  wa : dot (α+α) W A = 0
  wb : dot (α+α) W B = 0
  wc : dot (α+α) W C = 0

variable (t : Triple G α X A B C) (d : Pair G D α)
include t d

theorem Triple.outside (v : Y ∈ rootSpace G T (-α)) (h : Apart α X Y) :
    cliff A (cliff B Y) = cliff C Y := by
  have z := d.long_mem (d.short_mem t.a.1 t.u.1) (d.short_mem t.b.1 t.u.1)
  have e := t.prod
  rw [d.product t.u t.a.1 t.b.1 t.ab] at e
  have r := congrArg (cross X) e
  rw [d.splitting t.u z,d.splitting t.u t.c.1] at r
  rw [d.transport t.u v h t.a t.b t.ab,r]

theorem Triple.no_outside (f : Fourth G α A B C W) (v : Y ∈ rootSpace G T (-α))
    (h : Apart α X Y) : Y = 0 := by
  have e := congrArg (cliff W) (t.outside d v h)
  rw [d.anticommute f.w.1 t.a.1 f.wa (d.short_mem t.b.1 v),
    d.anticommute f.w.1 t.b.1 f.wb v,map_neg,neg_neg,
    d.anticommute f.w.1 t.c.1 f.wc v,t.outside d (d.short_mem f.w.1 v)
      (d.line_right t.u v h f.w)] at e
  have p : cliff C (cliff W Y) = 0 := by
    apply (smul_eq_zero.mp (show (2 : ℝ) • cliff C (cliff W Y) = 0 by
      rw [two_smul,← eq_neg_iff_add_eq_zero]; exact e)).resolve_left two_ne_zero
  have l := congrArg (cliff C) p
  rw [d.square t.c.1 (d.short_mem f.w.1 v),t.c.2,neg_one_smul,map_zero,neg_eq_zero] at l
  have j := congrArg (cliff W) l
  rw [d.square f.w.1 v,f.w.2,neg_one_smul,map_zero,neg_eq_zero] at j
  exact j

theorem Triple.remainder (v : Y ∈ rootSpace G T (-α)) :
    Apart α X (Y - (dot α X Y • X + cliff (cross X Y) X)) := by
  have z := d.long_mem t.u.1 v
  constructor
  · rw [map_sub,map_add,map_smul,smul_eq_mul,t.u.2,mul_one,dot_symm α X (cliff _ _),
      perpendicular,add_zero,sub_self]
  · rw [map_sub,map_add,map_smul,cross_self,smul_zero,zero_add,d.splitting t.u z,sub_self]

theorem Triple.expand (f : Fourth G α A B C W) (v : Y ∈ rootSpace G T (-α)) :
    Y = dot α X Y • X + cliff (cross X Y) X := by
  have z := d.long_mem t.u.1 v
  apply sub_eq_zero.mp
  apply t.no_outside d f (Submodule.sub_mem _ v (Submodule.add_mem _
    (Submodule.smul_mem _ _ t.u.1) (d.short_mem z t.u.1))) (t.remainder d v)

end QINilpotent.PaperII.DoubleWall
