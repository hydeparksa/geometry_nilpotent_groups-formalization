module

public import QINilpotent.PaperII.SymbolComplexDuality.Pairing

/-! The opposite Cartan coordinates for writing the inverse action by ordinary pullback. -/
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

namespace ChamberC

noncomputable def opposite (K : ChamberC H ι) : ChamberC H ι where
  axis t := -K.axis t
  mem t := Submodule.neg_mem _ (K.mem t)
  diagonal := by
    refine top_unique (K.diagonal.ge.trans (Submodule.span_mono ?_))
    rintro u ⟨σ,b⟩
    refine ⟨-σ,fun t => ?_⟩
    change dv H (-K.axis t) u = _
    rw [map_neg,LinearMap.neg_apply,show dv H (K.axis t) u = _ from b t,
      Pi.neg_apply,Complex.ofReal_neg,neg_smul]
  dir := K.dir
  neutral X h r := by
    rw [map_neg,LinearMap.neg_apply,neg_eq_zero] at r
    suffices Submodule.span ℂ (range K.axis) ≤
        Submodule.span ℂ (range fun t => -K.axis t) from this (K.neutral X h r)
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨t,rfl⟩
    exact neg_neg (K.axis t) ▸ Submodule.neg_mem _
      (Submodule.subset_span (R := ℂ) (s := range fun t => -K.axis t) ⟨t,rfl⟩)

theorem opposite_axis (K : ChamberC H ι) (t : ι) : K.opposite.axis t = -K.axis t := rfl
theorem opposite_dir (K : ChamberC H ι) : K.opposite.dir = K.dir := rfl

theorem opposite_negative : K.opposite.Negative X' ↔ K.Positive X' := by
  constructor
  · rintro ⟨m,s,h,b⟩
    rw [opposite_axis,opposite_dir,map_neg,LinearMap.neg_apply] at b
    exact ⟨m,-s,neg_pos.mpr h,by rw [Complex.ofReal_neg,neg_smul,← b,neg_neg]⟩
  rintro ⟨m,s,h,b⟩
  exact ⟨m,-s,neg_lt_zero.mpr h,by rw [opposite_axis,opposite_dir,map_neg,LinearMap.neg_apply,
    b,Complex.ofReal_neg,neg_smul]⟩

theorem opposite_at : K.opposite.At σ X' ↔ K.At (-σ) X' := by
  constructor
  · rintro ⟨m,b⟩
    refine ⟨m,fun t => ?_⟩
    have r := b t
    rw [adj,opposite_axis,map_neg,LinearMap.neg_apply] at r
    rw [adj,Pi.neg_apply,Complex.ofReal_neg,neg_smul,← r,neg_neg]
  rintro ⟨m,b⟩
  refine ⟨m,fun t => ?_⟩
  rw [adj,opposite_axis,map_neg,LinearMap.neg_apply,
    show comm V (K.axis t) X' = _ from b t,Pi.neg_apply,Complex.ofReal_neg,neg_smul,neg_neg]

theorem opposite_roots (p : PolarGroup (fullGroup H.horizontal)) (K : ChamberC H ι) :
    K.opposite.positiveRoots = K.positiveRoots := by
  ext β
  constructor
  · rintro ⟨v,X,n,b⟩
    obtain ⟨Y,y,h⟩ := (opposite_at.mp b).opposing p n
    exact ⟨v,Y,y,by rwa [neg_neg] at h⟩
  rintro ⟨v,X,n,b⟩
  obtain ⟨Y,y,h⟩ := b.opposing p n
  exact ⟨v,Y,y,opposite_at.mpr h⟩

theorem opposite_cone (p : PolarGroup (fullGroup H.horizontal)) (K : ChamberC H ι) :
    K.opposite.cone = K.cone := by rw [cone,opposite_roots p,cone]

theorem opposite_simple (p : PolarGroup (fullGroup H.horizontal)) :
    K.opposite.Simple σ ↔ K.Simple σ := by rw [Simple,opposite_roots p,Simple]

end ChamberC

end SymbolComplex

end QINilpotent.PaperII
