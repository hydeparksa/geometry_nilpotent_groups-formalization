module

public import QINilpotent.PaperII.SymbolComplexDuality.Linear

/-! Transposition for the infinitesimal action and symmetry of the root system. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolComplex
open SymbolTest Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped TensorProduct ComplexConjugate RealInnerProductSpace InnerProduct ContDiff

universe uv
variable {G L : Type*} {V : Type uv} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {n j k r q : ℕ}
    {x y : L} {u v : V} {C : Chain L n} {B : Chain L (n+1)}
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {X Y : V →L[ℝ] V}
variable {x' y' : Vec L} {u' v' : Vec V} {C' : Vec (Chain L n)} {B' : Vec (Chain L (n+1))}
    {α : Dual ℂ (Vec L)} {ξ : Dual ℂ (Vec V)}
variable {E F J : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] [AddCommGroup J] [Module ℝ J]
    {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {G₀ : Subgroup (V ≃ₗ[ℝ] V)} {u₀ : (V →L[ℝ] V) → End ℝ E}
    {X' Y' : Vec (V →L[ℝ] V)}
variable {ι : Type*} {σ θ κ δ ν μ : ι → ℝ}
variable {K : ChamberC H ι} {ρ : Dual ℂ (Vec V)} {R : Cohomology H n q M}

theorem dv_bil (H : Stratified e D i c) (X : Vec (V →L[ℝ] V)) (x y : Vec V) :
    (euclid V).flat (dv H X x) y = (euclid V).flat x (dv H (transposeC V X) y) := by
  have t := dv_adj H (bar X) (bar x) y
  rw [transposeC_bar,show dv H (bar X) (bar x) = bar (dv H X x) from
    (bar_bilinear (diffV (fullGroup H.horizontal)).d X x).symm,
    RealPair.bil_bar,RealPair.bil_bar] at t
  exact t

theorem dm_bil (R : Cohomology H n q M) (X : Vec (V →L[ℝ] V)) (x y : Vec M) :
    (euclid M).flat (dm R X x) y = (euclid M).flat x (dm R (transposeC V X) y) := by
  have t := dm_adj R (bar X) (bar x) y
  rw [transposeC_bar,show dm R (bar X) (bar x) = bar (dm R X x) from
    (bar_bilinear (diffM (closed_full H) R.ρ).d X x).symm,
    RealPair.bil_bar,RealPair.bil_bar] at t
  exact t

theorem comm_bil (X Y Z : Vec (V →L[ℝ] V)) :
    (hilbert V).flat (comm V X Y) Z = (hilbert V).flat Y (comm V (transposeC V X) Z) := by
  have t := comm_adj (bar X) (bar Y) Z
  rw [transposeC_bar,comm,← bar_bilinear,RealPair.bil_bar,RealPair.bil_bar] at t
  exact t

theorem ChamberC.At.opposing (p : PolarGroup (fullGroup H.horizontal)) (h : K.At σ X')
    (n : X' ≠ 0) : ∃ Y ≠ 0, K.At (-σ) Y := by
  let l := (hilbert V).flat (transposeC V X')
  have e : RowEig K.adj (-σ) l := by
    intro t Y
    change (hilbert V).flat (transposeC V X') (comm V (K.axis t) Y) = _
    rw [← transposeC_transposeC (K.axis t),← comm_bil,comm_skew,← transposeC_comm,
      show comm V (K.axis t) X' = _ from h.2 t,map_smul,map_neg,map_smul,
      LinearMap.neg_apply,LinearMap.smul_apply,Pi.neg_apply,Complex.ofReal_neg,neg_mul]
    rfl
  by_contra v
  have t : semisimpleC (fullGroup H.horizontal) ≤ l.ker := by
    apply K.root_span
    intro Y u γ b
    rw [LinearMap.mem_ker]
    by_contra c
    have d := b.pair e c
    exact v ⟨Y,fun eq => c (eq ▸ map_zero l),u,d ▸ b⟩
  have w := t (starOp_mem (closed_full H) p h.1)
  apply (hilbert V).h_ne (starOp_ne n)
  rw [RealPair.h,starOp,bar_base,bar_bar]
  exact LinearMap.mem_ker.mp w

end SymbolComplex

end QINilpotent.PaperII
