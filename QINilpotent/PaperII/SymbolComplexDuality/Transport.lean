module

public import QINilpotent.PaperII.SymbolComplexDuality.Opposite

/-! Transport of Cartans, root spaces and simple-root coordinates by negative transpose. -/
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

theorem dv_twist (H : Stratified e D i c) (X : Vec (V →L[ℝ] V)) (x y : Vec V) :
    (euclid V).flat (dv H (negTranspose V X) x) y = -(euclid V).flat x (dv H X y) := by
  rw [dv_bil,negTranspose_apply,map_neg,transposeC_transposeC,map_neg,LinearMap.neg_apply,map_neg]

theorem dm_twist (R : Cohomology H n q M) (X : Vec (V →L[ℝ] V)) (x y : Vec M) :
    (euclid M).flat (dm R (negTranspose V X) x) y = -(euclid M).flat x (dm R X y) := by
  rw [dm_bil,negTranspose_apply,map_neg,transposeC_transposeC,map_neg,LinearMap.neg_apply,map_neg]

namespace ChamberC

noncomputable def transport (K : ChamberC H ι) (p : PolarGroup (fullGroup H.horizontal)) :
    ChamberC H ι where
  axis t := negTranspose V (K.axis t)
  mem t := negTranspose_mem (closed_full H) p (K.mem t)
  diagonal := by
    obtain ⟨f⟩ := K.diagonal.frame
    let b := f.basis.dualBasis.map (euclid V).flat.symm
    refine top_unique (b.span_eq.ge.trans (Submodule.span_mono ?_))
    rintro _ ⟨j,rfl⟩
    refine ⟨-f.wt j,fun t => (euclid V).flat.injective (LinearMap.ext fun y => ?_)⟩
    change (euclid V).flat (dv H (negTranspose V (K.axis t)) (b j)) y = _
    have eq : (euclid V).flat (b j) = f.basis.coord j := by
      rw [show b j = _ from Basis.map_apply _ _ j,LinearEquiv.apply_symm_apply]
      exact LinearMap.ext (fun y => Basis.dualBasis_apply f.basis j y)
    rw [dv_twist,map_smul,LinearMap.smul_apply,eq,show f.basis.coord j (dv H (K.axis t) y) = _
      from f.coord j t y,Pi.neg_apply,Complex.ofReal_neg,smul_eq_mul,neg_mul]
  dir := K.dir
  neutral X h r := by
    have m := negTranspose_mem (closed_full H) p h
    have t : comm V (K.axis K.dir) (negTranspose V X) = 0 := by
      apply negTranspose_injective
      rw [negTranspose_comm,negTranspose_negTranspose,map_zero]
      exact r
    have v := Submodule.mem_map_of_mem (f := negTranspose V) (K.neutral _ m t)
    rw [Submodule.map_span,negTranspose_negTranspose,← Set.range_comp] at v
    exact v

variable (p : PolarGroup (fullGroup H.horizontal))

theorem transport_axis (K : ChamberC H ι) (t : ι) :
    (K.transport p).axis t = negTranspose V (K.axis t) := rfl
theorem transport_dir (K : ChamberC H ι) : (K.transport p).dir = K.dir := rfl

theorem transport_at : (K.transport p).At σ X' ↔ K.At σ (negTranspose V X') := by
  constructor
  · rintro ⟨m,b⟩
    refine ⟨negTranspose_mem (closed_full H) p m,fun t => ?_⟩
    have r := congrArg (negTranspose V) (b t)
    rw [adj,transport_axis,negTranspose_comm,negTranspose_negTranspose,map_smul] at r
    exact r
  rintro ⟨m,b⟩
  have v := negTranspose_mem (closed_full H) p m
  rw [negTranspose_negTranspose] at v
  refine ⟨v,fun t => negTranspose_injective ?_⟩
  rw [adj,transport_axis,negTranspose_comm,negTranspose_negTranspose,map_smul]
  exact b t

theorem transport_roots (K : ChamberC H ι) :
    (K.transport p).positiveRoots = K.positiveRoots := by
  ext β
  constructor
  · rintro ⟨v,X,n,b⟩
    exact ⟨v,_,(map_ne_zero_iff _ negTranspose_injective).mpr n,(transport_at p).mp b⟩
  rintro ⟨v,X,n,b⟩
  refine ⟨v,negTranspose V X,(map_ne_zero_iff _ negTranspose_injective).mpr n,
    (transport_at p).mpr ?_⟩
  rwa [negTranspose_negTranspose]

theorem transport_cone (K : ChamberC H ι) :
    (K.transport p).cone = K.cone := by rw [cone,transport_roots p,cone]

theorem transport_simple : (K.transport p).Simple σ ↔ K.Simple σ := by
  rw [Simple,transport_roots p,Simple]

end ChamberC

end SymbolComplex

end QINilpotent.PaperII
