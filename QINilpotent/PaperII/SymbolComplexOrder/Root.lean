module

public import QINilpotent.PaperII.SymbolComplexRoots.Line
public import QINilpotent.PaperII.SymbolComplexOrder.Projection

/-! Positive roots are recorded by the losses of their lowering operators. The order is addition of these roots. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolComplex
open SymbolTest Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped TensorProduct RealInnerProductSpace InnerProduct ContDiff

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
variable {β γ : ι → ℝ}

def At (K : ChamberC H ι) (β : ι → ℝ) (X : Vec (V →L[ℝ] V)) :=
  X ∈ semisimpleC (fullGroup H.horizontal) ∧ Eig K.adj β X

def positiveRoots (K : ChamberC H ι) : Set (ι → ℝ) :=
  {β | 0 < β K.dir ∧ ∃ X ≠ 0, K.At (-β) X}

noncomputable def cone (K : ChamberC H ι) := AddSubmonoid.closure K.positiveRoots

def Simple (K : ChamberC H ι) (β : ι → ℝ) :=
  β ∈ K.positiveRoots ∧ ∀ γ ∈ K.positiveRoots, ∀ δ ∈ K.positiveRoots, β ≠ γ + δ

theorem At.negative (h : K.At (-β) X') (v : 0 < β K.dir) : K.Negative X' :=
  ⟨h.1,_,neg_lt_zero.mpr v,h.2 K.dir⟩

theorem At.positive (h : K.At β X') (v : 0 < β K.dir) : K.Positive X' :=
  ⟨h.1,_,v,h.2 K.dir⟩

theorem At.root (h : K.At β X') (v : β K.dir < 0) (n : X' ≠ 0) : -β ∈ K.positiveRoots :=
  ⟨neg_pos.mpr v,X',n,by rwa [neg_neg]⟩

theorem At.neutral (h : K.At β X') (v : β K.dir = 0) :
    X' ∈ Submodule.span ℂ (range K.axis) :=
  K.neutral X' h.1 (by rw [show comm V (K.axis K.dir) X' = _ from h.2 K.dir,v,
    Complex.ofReal_zero,zero_smul])

theorem At.shift (h : K.At β X') (v : Eig K.hor θ u') : Eig K.hor (θ+β) (dv H X' u') :=
  ChamberC.shift h.1 h.2 v

theorem cone_nonneg (m : β ∈ K.cone) : 0 ≤ β K.dir := by
  induction m using AddSubmonoid.closure_induction with
  | mem γ p => exact le_of_lt p.1
  | zero => exact le_rfl
  | add _ _ _ _ h t => exact add_nonneg h t

theorem cone_pos (m : β ∈ K.cone) (n : β ≠ 0) : 0 < β K.dir := by
  induction m using AddSubmonoid.closure_induction with
  | mem γ p => exact p.1
  | zero => exact (n rfl).elim
  | add a b u v h t =>
    by_cases w : a = 0
    · subst a
      rw [zero_add] at n ⊢
      exact t n
    exact add_pos_of_pos_of_nonneg (h w) (cone_nonneg v)

end ChamberC

end SymbolComplex

end QINilpotent.PaperII
