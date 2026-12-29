module

public import QINilpotent.PaperI.BoxBalls.Shift

/-! The only output needed from the local rescaling is the existence of a linear approximation on an ordinary ball. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c) [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
variable {Z ι : Type*} [AddCommGroup Z] [Module ℝ Z]
    {τ : Triple V Z} (f : Flag.Frame τ ι)
variable {Ω : Type*}
variable (M : Family G V Ω) {H} (U : Substitution H)
variable (Q : Set G) {κ σ d C K R : ℝ} {m n j : ℕ}
variable {f M U Q}
variable {a h ρ E : ℝ}

def BallFit (P : Horizontal e D V) (u : G → V) (x : G) (r E : ℝ) : Prop :=
  ∃ A : V →ₗ[ℝ] V, ∀ {y : G}, dist 1 y ≤ r → ‖u (x*y) - u x - A (P.p y)‖ ≤ E

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ L] [IsTopologicalGroup G] in
theorem BallFit.mono {P : Horizontal e D V} {u : G → V} {x : G} {r r' E' : ℝ}
    (h : BallFit P u x r E) (hr : r' ≤ r) (he : E ≤ E') : BallFit P u x r' E' := by
  obtain ⟨A,hA⟩ := h
  exact ⟨A,fun {_} hy => (hA (hy.trans hr)).trans he⟩

theorem Record.approximation [Fintype ι] (z : Record f M U Q κ σ C n)
    (b : BoxInterior f U Q ρ) (x : G) (ha : 0 < a) (hh : 0 < h) (hle : h ≤ 1)
    (bound : ∀ w ∈ Q, ‖M.error f U z.ω (z.shift x) (z.r*a) (z.t*h) w‖ ≤ z.ε * E) :
    BallFit H.horizontal z.u x (ρ * (a*h)) (pieceBound f * a * E) := by
  refine ⟨z.ε⁻¹ • (M.slope f U z.ω (z.shift x) (z.r*a) (z.t*h) - z.A),?_⟩
  intro y hy
  rw [z.change_scale ha hh,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr z.epos.le),
    inv_mul_le_iff₀ z.epos]
  refine (stretch_small f ha hh hle _).trans ?_
  exact (mul_le_mul_of_nonneg_left (bound _ (b ha hh hle hy))
    (mul_nonneg (pieceBound_nonneg f) ha.le)).trans_eq (by ring)

end QINilpotent.PaperI.Geometry
