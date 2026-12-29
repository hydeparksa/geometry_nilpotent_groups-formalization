module

public import QINilpotent.PaperI.BallCoordinates.Vanish

/-! Products and negligible relative displacements of moving points. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Filter Topology MeasureTheory
open scoped ENNReal Pointwise

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {c : ℕ}
    {C : CentralFiltration e c}

namespace Split
variable (P : Split C)
variable [FiniteDimensional ℝ L]
variable {B : Set G}
variable {I : Type*} {l : Filter I} {n : I → ℕ} {u : I → G}

variable {v : I → G} {x y : L}

theorem moving_prod (hn : Tendsto n l atTop)
    (hu : Tendsto (fun i => P.normal (n i) (u i)) l (𝓝 x))
    (hv : Tendsto (fun i => P.normal (n i) (v i)) l (𝓝 y)) :
    Tendsto (fun i => P.normal (n i) (u i * v i)) l (𝓝 (P.prod 0 x y)) := by
  have t := (P.polynomial.continuous.tendsto (0,x,y)).comp
    ((dy_small.comp hn).prodMk_nhds (hu.prodMk_nhds hv))
  simp only [P.normal_mul]
  exact t

theorem difference (hn : Tendsto n l atTop)
    (hu : Tendsto (fun i => P.normal (n i) (u i)) l (𝓝 x))
    (hv : Tendsto (fun i => P.normal (n i) (v i)) l (𝓝 x)) :
    Tendsto (fun i => P.normal (n i) ((u i)⁻¹ * v i)) l (𝓝 0) := by
  have h : Tendsto (fun i => P.normal (n i) ((u i)⁻¹)) l (𝓝 (-x)) := by
    simp only [P.normal_inv]
    exact hu.neg
  simpa only [P.prod_neg] using P.moving_prod hn h hv

theorem follow (hn : Tendsto n l atTop)
    (hu : Tendsto (fun i => P.normal (n i) (u i)) l (𝓝 x))
    (h : Tendsto (fun i => P.normal (n i) ((u i)⁻¹ * v i)) l (𝓝 0)) :
    Tendsto (fun i => P.normal (n i) (v i)) l (𝓝 x) := by
  simpa only [P.prod_right,mul_inv_cancel_left] using
    P.moving_prod hn hu (v := fun i => (u i)⁻¹ * v i) h

omit [FiniteDimensional ℝ L] in
theorem atScale_tendsto (l : Filter I) (n : I → ℕ) (x : L) :
    Tendsto (fun i => P.normal (n i) (P.atScale (n i) x)) l (𝓝 x) := by
  simp only [P.normal_atScale]
  exact tendsto_const_nhds

end Split

end QINilpotent.PaperI.Scaling
