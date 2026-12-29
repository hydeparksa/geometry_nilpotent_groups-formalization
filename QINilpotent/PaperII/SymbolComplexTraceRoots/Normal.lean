module

public import QINilpotent.PaperII.SymbolComplexTraceRoots.Real

/-! Normalise a pair of opposite root vectors by their bilinear trace pairing. -/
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
namespace TraceRoots
variable {β γ : ι → ℝ} {Z' : Vec (V →L[ℝ] V)}
    {A' : Spectrum K.hor}

structure RootPair (K : ChamberC H ι) (β : ι → ℝ) where
  low : Vec (V →L[ℝ] V)
  high : Vec (V →L[ℝ] V)
  down : K.At (-β) low
  up : K.At β high
  unit : traceForm V high low = 1

theorem row_trace (h : K.At (-β) X') : RowEig K.adj β (traceForm V X') := by
  intro t Y
  rw [ChamberC.adj,← traceForm_invariant,comm_skew X' (K.axis t),
    show comm V (K.axis t) X' = _ from h.2 t,Pi.neg_apply,Complex.ofReal_neg,neg_smul,
    neg_neg,map_smul,LinearMap.smul_apply,smul_eq_mul]

theorem rootPair (p : PolarGroup (fullGroup H.horizontal)) (m : β ∈ K.positiveRoots) :
    Nonempty (RootPair K β) := by
  obtain ⟨_,X,n,a⟩ := m
  have t : ∃ Y, K.At β Y ∧ traceForm V X Y ≠ 0 := by
    by_contra v
    have d : semisimpleC (fullGroup H.horizontal) ≤ (traceForm V X).ker := by
      apply K.root_span
      intro Y y γ b
      rw [LinearMap.mem_ker]
      by_contra z
      exact v ⟨Y,⟨y,(b.pair (row_trace a) z) ▸ b⟩,z⟩
    exact traceForm_star_ne n (d (starOp_mem (closed_full H) p a.1))
  obtain ⟨Y,y,b⟩ := t
  refine ⟨⟨X,(traceForm V X Y)⁻¹ • Y,a,⟨Submodule.smul_mem _ _ y.1,fun t => ?_⟩,?_⟩⟩
  · rw [map_smul,y.2 t,smul_comm]
  rw [traceForm_symm,map_smul,smul_eq_mul,inv_mul_cancel₀ b]

namespace RootPair

variable (f : RootPair K β)

noncomputable def axis := comm V f.high f.low

theorem low_ne : f.low ≠ 0 := by
  intro v
  have t := f.unit
  rw [v,map_zero] at t
  exact zero_ne_one t

theorem mem : f.axis ∈ K.cartan :=
  (f.up.bracket f.down).neutral (by rw [add_neg_cancel,Pi.zero_apply])

theorem value (t : ι) : traceForm V f.axis (K.axis t) = (β t : ℂ) := by
  rw [axis,traceForm_invariant,comm_skew,
    show comm V (K.axis t) f.low = _ from f.down.2 t,
    Pi.neg_apply,Complex.ofReal_neg,neg_smul,neg_neg,map_smul,f.unit,smul_eq_mul,mul_one]

theorem real : RealElement K f.axis :=
  ⟨f.mem,fun t => by rw [f.value,Complex.ofReal_im]⟩

theorem positive (t : 0 < β K.dir) : 0 < (traceForm V f.axis f.axis).re := by
  refine f.real.positive ?_
  intro e
  have v := f.value K.dir
  rw [e,map_zero,LinearMap.zero_apply,eq_comm,Complex.ofReal_eq_zero] at v
  exact t.ne' v

theorem acts (m : X' ∈ K.cartan) : comm V X' f.low = -traceForm V f.axis X' • f.low ∧
    comm V X' f.high = traceForm V f.axis X' • f.high := by
  induction m using Submodule.span_induction with
  | mem Z z =>
    obtain ⟨t,rfl⟩ := z
    rw [f.value]
    exact ⟨by rw [show comm V (K.axis t) f.low = _ from f.down.2 t,Pi.neg_apply,
      Complex.ofReal_neg],f.up.2 t⟩
  | zero => simp
  | add X Y _ _ r s =>
    simp only [map_add,LinearMap.add_apply,r.1,r.2,s.1,s.2,neg_add,add_smul,and_self]
  | smul t X _ r =>
    simp only [map_smul,LinearMap.smul_apply,r.1,r.2,smul_eq_mul,mul_neg,smul_smul,and_self]

end RootPair

end TraceRoots

end SymbolComplex

end QINilpotent.PaperII
