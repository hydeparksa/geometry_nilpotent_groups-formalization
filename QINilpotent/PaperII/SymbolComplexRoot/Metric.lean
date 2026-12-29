module

public import QINilpotent.PaperII.SymbolComplexMetric.Bracket

/-! The vector representing a positive root in the Hermitian trace metric. -/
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
variable {E J : Type*} [AddCommMonoid E] [Module ℝ E] [Module.Finite ℝ E]
    [AddCommMonoid J] [Module ℝ J] [Module.Finite ℝ J]
    {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {G₀ : Subgroup (V ≃ₗ[ℝ] V)} {u₀ : (V →L[ℝ] V) → End ℝ E}
    {X' Y' : Vec (V →L[ℝ] V)}
variable {ι : Type*} {σ θ κ δ ν μ : ι → ℝ}
variable {K : ChamberC H ι} {ρ : Dual ℂ (Vec V)} {R : Cohomology H n q M}
namespace ChamberC
variable {β γ : ι → ℝ} {Z' : Vec (V →L[ℝ] V)}
    (p : PolarGroup (fullGroup H.horizontal)) (h : K.Hermitian)

noncomputable abbrev norm2 (X : Vec (V →L[ℝ] V)) := ((hilbert V).h X X).re

theorem norm2_eq (X : Vec (V →L[ℝ] V)) : (norm2 X : ℂ) = (hilbert V).h X X :=
  Complex.conj_eq_iff_re.mp ((hilbert V).h_sym X X)

noncomputable def rootH (X : Vec (V →L[ℝ] V)) :=
  (norm2 X : ℂ)⁻¹ • comm V (starOp X) X

noncomputable abbrev cartan (K : ChamberC H ι) := Submodule.span ℂ (range K.axis)

theorem cartan_ext (a : X' ∈ K.cartan) (b : Y' ∈ K.cartan)
    (t : ∀ i, (hilbert V).h (K.axis i) X' = (hilbert V).h (K.axis i) Y') : X' = Y' := by
  let B := hilbert V
  have d : K.cartan ≤ (B.h (X'-Y')).ker := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    change (hilbert V).h (X'-Y') (K.axis i) = 0
    rw [← RealPair.h_sym,map_sub,t,sub_self,map_zero]
  exact sub_eq_zero.mp (of_not_not fun v => B.h_ne v (d (Submodule.sub_mem _ a b)))

include p h in
theorem At.cross (a : K.At (-β) X') (b : K.At (-β) Y') :
    comm V (starOp X') Y' ∈ K.cartan := by
  have w := (a.star p h).bracket b
  rw [neg_neg,add_neg_cancel] at w
  exact w.neutral rfl

include p h in
theorem At.cartan (a : K.At (-β) X') : rootH X' ∈ K.cartan :=
  K.cartan.smul_mem _ (a.cross p h a)

theorem At.inner_cross (a : K.At (-β) X') (t : ι) (Y : Vec (V →L[ℝ] V)) :
    (hilbert V).h (K.axis t) (comm V (starOp X') Y) = (β t : ℂ) * (hilbert V).h X' Y := by
  rw [← comm_adj,comm_skew X' (K.axis t),show comm V (K.axis t) X' = _ from a.2 t,
    Pi.neg_apply,Complex.ofReal_neg,neg_smul,neg_neg,RealPair.h_smul,
    Complex.conj_ofReal,LinearMap.smul_apply,smul_eq_mul]

theorem At.root_value (a : K.At (-β) X') (n : X' ≠ 0) (t : ι) :
    (hilbert V).h (K.axis t) (rootH X') = β t := by
  rw [rootH,map_smul,smul_eq_mul,a.inner_cross t,norm2_eq,mul_left_comm,
    inv_mul_cancel₀ ((hilbert V).h_ne n),mul_one]

theorem At.root_ne (a : K.At (-β) X') (n : X' ≠ 0) (v : 0 < β K.dir) : rootH X' ≠ 0 := by
  intro z
  have e := a.root_value n K.dir
  rw [z,map_zero] at e
  exact (Complex.ofReal_ne_zero.mpr v.ne') e.symm

include p h in
theorem At.root_eq (a : K.At (-β) X') (b : K.At (-β) Y') (n : X' ≠ 0) (m : Y' ≠ 0) :
    rootH X' = rootH Y' :=
  cartan_ext (a.cartan p h) (b.cartan p h) fun t => by rw [a.root_value n,b.root_value m]

include p h in
theorem At.root_add (a : K.At (-β) X') (b : K.At (-γ) Y') (c : K.At (-δ) Z')
    (n : X' ≠ 0) (m : Y' ≠ 0) (k : Z' ≠ 0) (d : β = γ + δ) :
    rootH X' = rootH Y' + rootH Z' :=
  cartan_ext (a.cartan p h) (K.cartan.add_mem (b.cartan p h) (c.cartan p h))
    fun t => by rw [a.root_value n,map_add,b.root_value m,c.root_value k,d,
      Pi.add_apply,Complex.ofReal_add]

end ChamberC

end SymbolComplex

end QINilpotent.PaperII
