module

public import QINilpotent.PaperII.SymbolComplexRoot.Line
public import QINilpotent.PaperII.SymbolComplexRoot.Finite

/-! Simple absolute roots form an obtuse family for the trace pairing. -/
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

theorem At.zero_of_neutral (a : K.At β X') (v : β K.dir = 0) (n : X' ≠ 0) : β = 0 := by
  ext i
  have t : K.cartan ≤ (K.adj i).ker := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j,rfl⟩
    exact K.axes_commute _ _
  have s := LinearMap.mem_ker.mp (t (a.neutral v))
  rw [a.2 i,smul_eq_zero] at s
  exact Complex.ofReal_eq_zero.mp (s.resolve_right n)

include p h in
theorem Simple.orthogonal (u : K.Simple β) (v : K.Simple γ) (d : β ≠ γ)
    (a : K.At (-β) X') (b : K.At (-γ) Y') : comm V (starOp X') Y' = 0 := by
  by_contra n
  have t := (a.star p h).bracket b
  rw [neg_neg,← sub_eq_add_neg] at t
  rcases lt_trichotomy ((β-γ) K.dir) 0 with l|l|l
  · exact v.2 _ u.1 _ (t.root l n) (by abel)
  · exact d (sub_eq_zero.mp (t.zero_of_neutral l n))
  exact u.2 _ ⟨l,_,starOp_ne n,t.star p h⟩ _ v.1
    (by abel)

abbrev Node (K : ChamberC H ι) := {β // K.Simple β}

noncomputable instance nodeFintype (K : ChamberC H ι) : Fintype (Node K) :=
  (K.finite_roots.subset (t := {β | K.Simple β}) fun _ m => m.1).fintype

noncomputable def simpleVector (b : K.Node) := Classical.choose b.2.1.2

theorem simpleVector_ne (b : K.Node) : simpleVector b ≠ 0 :=
  (Classical.choose_spec b.2.1.2).1

theorem simpleVector_at (b : K.Node) : K.At (-b.val) (simpleVector b) :=
  (Classical.choose_spec b.2.1.2).2

noncomputable def normal (b : K.Node) := rootH (simpleVector b)

theorem normal_value (b : K.Node) (i : ι) : (hilbert V).h (K.axis i) (normal b) = b.val i :=
  (simpleVector_at b).root_value (simpleVector_ne b) i

include p h

theorem normal_mem (b : K.Node) : normal b ∈ K.cartan :=
  (simpleVector_at b).cartan p h

theorem normal_off (b a : K.Node) (d : b ≠ a) :
    ((hilbert V).h (normal b) (normal a)).re ≤ 0 :=
  root_inner_nonpos (simpleVector_ne a) (simpleVector_ne b)
    (a.2.orthogonal p h b.2 (fun t => d (Subtype.ext t.symm)) (simpleVector_at a)
      (simpleVector_at b))

end ChamberC

end SymbolComplex

end QINilpotent.PaperII
