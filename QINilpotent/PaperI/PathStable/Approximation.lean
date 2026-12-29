module

public import QINilpotent.PaperI.PathStable.First

/-! Both first-coordinate estimates and the lift to the stable subspace. -/
@[expose] public section
namespace QINilpotent.PaperI.Detection
open Module Set
open Mark Scaling Filter Topology MeasureTheory
open scoped ENNReal Pointwise

variable {H : Type*} [LieRing H] [LieAlgebra ℝ H] {N : LieIdeal ℝ H}
    {U W Z : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W]
    [AddCommGroup Z] [Module ℝ Z]
    {V : Piece N (Mark.second N) U} (T : Piece (Mark.second N) (third N) W) {q : H →ₗ[ℝ] Z}
    {C : Submodule ℝ U}
    {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {D : Bisection μ I} {x : I → Ω → H}
    {E : Submodule ℝ U} {s : I → Ω → E} {ε : ℝ}
variable {J : Type*} [AddCommGroup J] [Module ℝ J] (p : U →ₗ[ℝ] J)
    {f : I → Ω → J} (P : J →ₗ[ℝ] Image E p) (pr : ∀ a : Image E p, P a.val = a)

structure FirstData (V : Piece N (Mark.second N) U) (D : Bisection μ I) (x : I → Ω → H)
    (E : Submodule ℝ U) (ε : ℝ) (p : U →ₗ[ℝ] J) (f : I → Ω → J) : Prop where
  pos : 0 < ε
  small : ε ≤ 1/5
  gain : Growth μ D.size (1-ε) (fun i ω => outside E (V.p (x i ω)))
  gauge : Growth μ D.size (1-ε) (fun i ω => f i ω - p (V.p (x i ω)))

namespace FirstData

variable {p} (h : FirstData V D x E ε p f)
include h

theorem projected : Growth μ D.size (1-ε)
    (fun i ω => P (f i ω) - P (p (V.p (x i ω)))) := by
  simpa only [map_sub] using h.gauge.linear P

include pr

theorem off : Growth μ D.size (1-ε) (fun i ω => f i ω - (P (f i ω)).val) := by
  let A := LinearMap.id - (Image E p).subtype.comp P
  have g := (h.gauge.add (h.gain.linear p)).linear A
  apply g.congr
  intro i
  filter_upwards with ω
  let v := V.p (x i ω)
  let a := onto E p (inward E v)
  have he : A a.val = 0 := sub_eq_zero.mpr (congrArg Subtype.val (pr a)).symm
  have hb : (f i ω - p v) + p (outside E v) = f i ω - a.val := by
    rw [sub_add,← map_sub,← inward_val]
    rfl
  change A ((f i ω - p v) + p (outside E v)) = A (f i ω)
  rw [hb,map_sub,he,sub_zero]

theorem approximation (g : IntrinsicPath V D x) :
    Approximation V D x E ε (fun i ω => adjust p P (V.p (x i ω)) (f i ω)) := by
  let s := fun i ω => adjust p P (V.p (x i ω)) (f i ω)
  have err : Growth μ D.size (1-ε) (fun i ω => V.p (x i ω) - (s i ω).val) := by
    simp only [s,adjust_error p P pr]
    exact h.gain.sub ((h.gauge.add (h.gain.linear p)).linear _)
  have m := Match.of_left g.first h.pos.le (y := fun i ω => (s i ω).val) err
  refine ⟨h.pos,h.small,?_,err⟩
  simpa only [inward_fix] using m.right.linear (inward E)

end FirstData

end QINilpotent.PaperI.Detection
