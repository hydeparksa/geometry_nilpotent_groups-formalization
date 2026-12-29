module

public import QINilpotent.PaperII.SymbolComplexTwist.Order
public import QINilpotent.PaperII.SymbolComplexTwist.Covariance
public import QINilpotent.PaperII.SymbolComplexRoot.Mark
public import QINilpotent.PaperII.SymbolComplexOrder.Gap

/-! The highest horizontal weight and its marks are preserved by the adjusted group. -/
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
    {u v : V} {C : Chain L n} {B : Chain L (n+1)}
    {A : L →L[ℝ] L} {X B P : V →L[ℝ] V}
variable {x' y' : Vec L} {u' v' : Vec V} {C' : Vec (Chain L n)} {B' : Vec (Chain L (n+1))}
    {α : Dual ℂ (Vec L)} {ξ : Dual ℂ (Vec V)}
variable {E J : Type*} [AddCommMonoid E] [Module ℝ E] [Module.Finite ℝ E]
    [AddCommMonoid J] [Module ℝ J] [Module.Finite ℝ J]
    {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {G₀ : Subgroup (V ≃ₗ[ℝ] V)} {u₀ : (V →L[ℝ] V) → End ℝ E}
    {X' Y' : Vec (V →L[ℝ] V)}
variable {ι : Type*} {σ θ κ δ ν μ : ι → ℝ}
variable {K : ChamberC H ι} {ρ : Dual ℂ (Vec V)} {R : Cohomology H n q M}
variable {T U : Submodule ℝ (V →L[ℝ] V)} {Y : T}
    {χ ψ : T →ₗ[ℝ] ℝ}
variable {Γ : ChamberC H (Axes (fullGroup H.horizontal) T U)}
    {β γ : Axes (fullGroup H.horizontal) T U → ℝ}
variable {F A' Z W : V →L[ℝ] V}
variable {d : Aligned H Y U}
variable {η : Axes (fullGroup H.horizontal) T U → ℝ} {a : Adjusts d F}

theorem ChamberC.Mark.moves (p : PolarGroup (fullGroup H.horizontal)) (r : K.Hermitian)
    (h : K.Maximal μ) (k : K.Mark μ θ) (u : Eig K.hor μ u') (v : u' ≠ 0) :
    ∃ X, K.At (-θ) X ∧ dv H X u' ≠ 0 := by
  obtain ⟨b,X,_,t,x,y,z⟩ := k
  refine ⟨X,t,fun m => ?_⟩
  have l := t.star p r
  rw [neg_neg] at l
  have e := (diffV _).leibnizC (mem_algebra (closed_full H) l.1)
    (mem_algebra (closed_full H) t.1) u'
  change dv H (starOp X) (dv H X u') =
    dv H X (dv H (starOp X) u') + dv H (comm V (starOp X) X) u' at e
  rw [m,map_zero,l.raise_zero b.1 h u,map_zero,zero_add] at e
  have f := z u' u
  rw [coroot] at f
  nth_rw 2 [rootH] at f
  rw [map_smul (dv H),LinearMap.smul_apply,map_smul (dv H),LinearMap.smul_apply,← e,
    smul_zero,smul_zero] at f
  exact (smul_ne_zero (Complex.ofReal_ne_zero.mpr y.ne') v) f.symm

namespace Adjusts.Preserves
variable (m : a.Preserves) (x : Absolute H) (h : d.K.Highest η ρ)
include m x h

theorem fixes : a.twist η = η := by
  obtain ⟨u,t,v⟩ := h.unit
  have n : u ≠ 0 := fun q => zero_ne_one (by rwa [q,map_zero] at v)
  have k {B} (b : Adjusts d B) : η - b.twist η ∈ d.K.cone :=
    h.gaps_le x (AddSubmonoid.subset_closure ⟨_,
      ⟨_,fun p => n (b.inj (p.trans (map_zero _).symm)),b.eigen t⟩,rfl⟩)
  have z := m.cone (k a.adj)
  rw [map_sub,a.twist_cancel] at z
  by_contra v
  have i := ChamberC.cone_pos z (sub_ne_zero.mpr v)
  have j := ChamberC.cone_nonneg (k a)
  rw [Pi.sub_apply,sub_pos] at i
  exact i.not_ge (sub_nonneg.mp j)

theorem mark (p : d.K.Mark η β) : d.K.Mark η (a.twist β) := by
  obtain ⟨u,t,v⟩ := h.unit
  have n : u ≠ 0 := fun q => zero_ne_one (by rwa [q,map_zero] at v)
  obtain ⟨X,s,z⟩ := p.moves d.chamber.polar d.hermitian (h.maximal x) t n
  have e := a.root s
  rw [map_neg] at e
  have l := a.eigen t
  rw [m.fixes x h] at l
  apply e.mark d.chamber.polar d.hermitian (m.roots p.1).1 (h.maximal x) l
  rw [a.dv_rotate (mem_algebra d.chamber.closed s.1)]
  exact fun q => z (a.inj (q.trans (map_zero _).symm))

end Adjusts.Preserves

end SymbolComplex

end QINilpotent.PaperII
