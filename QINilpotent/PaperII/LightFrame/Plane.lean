module

public import QINilpotent.PaperII.HighestGraph.Column

/-! The two null rays and the transverse Euclidean space. We use pairing −2 to keep the matrix formulas rational. -/
@[expose] public section
namespace QINilpotent.PaperII.LightFrame
open Module Set LieAlgebra
open Matrix OrthogonalModel RankOne
open scoped RealInnerProductSpace

variable {I U : Type*} [DecidableEq I] [Fintype I] [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] {s : Signs ℝ I} {t i j : I}
    {X Y : Matrix I I ℝ} {a b : I → ℝ} {u v w : U} {r : ℝ}
attribute [local instance 100] LieRing.ofAssociativeRing

structure Plane (s : Signs ℝ I) (t i : I) (U : Type*)
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] where
  signature : Lorentz s t
  apart : i ≠ t
  dimension : 3 ≤ Fintype.card I
  unit : ∃ u : U, ‖u‖ = 1
  E : U →ₗ[ℝ] (I → ℝ)
  time : ∀ u, E u t = 0
  space : ∀ u, E u i = 0
  product : ∀ u v, s.form (E u) (E v) = ⟪u,v⟫
  full : ∀ z, ∃ (c d : ℝ) (u : U), z = c • ray t i 1 + d • ray t i (-1) + E u

namespace Plane
variable (p : Plane s t i U)
include p

theorem null : s.form (ray t i 1) (ray t i 1) = 0 :=
  p.signature.null p.apart (one_mul _)

theorem bottom : s.form (ray t i (-1)) (ray t i (-1)) = 0 :=
  p.signature.null p.apart (by norm_num)

theorem cross : s.form (ray t i 1) (ray t i (-1)) = -2 := by
  rw [p.signature.pair_ray p.apart]
  norm_num [ray,p.apart,p.apart.symm]

theorem live : ray t i 1 ≠ 0 := by
  intro z
  have g := congrFun z t
  simp [ray,p.apart.symm] at g

theorem perp (r : ℝ) (u : U) : s.form (ray t i r) (p.E u) = 0 := by
  rw [p.signature.pair_ray p.apart,p.time,p.space]
  ring

theorem perp' (u : U) (r : ℝ) : s.form (p.E u) (ray t i r) = 0 :=
  (s.form_symm _ _).trans (p.perp _ _)

theorem injective : Function.Injective p.E := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro u e
  apply inner_self_eq_zero (𝕜 := ℝ) |>.mp
  rw [← p.product,e,Signs.form,dotProduct_zero]

end Plane

end QINilpotent.PaperII.LightFrame
