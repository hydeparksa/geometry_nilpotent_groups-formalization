module

public import QINilpotent.PaperI.IntrinsicGrowth.Lower

/-! The rescaled defect of a product is the polynomial correction in the rescaled lower layers. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise

variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {r : I → ℝ}
    {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {c : ℕ}
    {C : CentralFiltration e c} (P : Split C)
    [FiniteDimensional ℝ L] [IsProbabilityMeasure μ]
    (O : Bisection μ I) {x : I → Ω → L}

omit [IsProbabilityMeasure μ] in
theorem scaled_cross (k : ℕ) {t : ℝ} (ht : t ≠ 0) (v w : L) :
    P.cross k t (P.head k (P.dil t v)) (P.head k (P.dil t w)) =
      t^(k+1) • (P.pr k (e.product (v,w)) - (P.pr k v + P.pr k w)) := by
  have h := P.triangular k t (P.dil t v) (P.dil t w)
  rw [P.prod_scale ht,P.pr_dil,P.pr_dil,P.pr_dil] at h
  rw [smul_sub,smul_add,h,add_sub_cancel_left]

theorem defect_power (law : ∀ i, x i =ᵐ[μ] fun ω =>
      e.product (O.before x i ω,O.after x i ω)) {k : ℕ}
    (h : ∀ j < k, Growth μ O.size (↑(j+1 : ℕ)) (fun i ω => P.pr j (x i ω))) :
    Growth μ O.size (↑(k+1 : ℕ)) (O.defect (fun i ω => P.pr k (x i ω))) := by
  apply (uniform_at_scale _).mpr
  have a := lower_uniform P (x := O.before x) (r := O.size) (k := k)
    fun j hj => (h j hj).before
  have b := lower_uniform P (x := O.after x) (r := O.size) (k := k)
    fun j hj => (h j hj).after
  have g := uniform_polynomial (inverse_scale.prod (a.prod b)) (P.poly_cross k
    (.linear (LinearMap.fst ℝ ℝ (L × L)))
    (.linear ((LinearMap.fst ℝ L L).comp (LinearMap.snd ℝ ℝ (L × L))))
    (.linear ((LinearMap.snd ℝ L L).comp (LinearMap.snd ℝ ℝ (L × L)))))
  apply g.congr
  intro z
  filter_upwards [law z.i] with ω hw
  change P.cross k z.R⁻¹ (P.head k (P.dil z.R⁻¹ (O.before x z.i ω)))
      (P.head k (P.dil z.R⁻¹ (O.after x z.i ω))) =
    z.R⁻¹ ^ (k+1) • (P.pr k (x z.i ω) -
      (P.pr k (O.before x z.i ω) + P.pr k (O.after x z.i ω)))
  rw [hw,scaled_cross P k (inv_ne_zero z.pos.ne')]

end QINilpotent.PaperI.Geometry
