module

public import QINilpotent.PaperII.SymbolPresentationWords.Formula
public import QINilpotent.PaperII.SymbolPresentationWords.Filter

/-! Representatives of a relation weight can be chosen in the span of words of that loss. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolComplex.Presentation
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
variable {K : ChamberC H ι} {ρ : Dual ℂ (Vec V)} {R : Cohomology H 1 q M}
variable {T U : Submodule ℝ (V →L[ℝ] V)} {Y : T}
    {χ ψ : T →ₗ[ℝ] ℝ}
variable {Γ : ChamberC H (Axes (fullGroup H.horizontal) T U)}
    {β γ : Axes (fullGroup H.horizontal) T U → ℝ}
variable {F A' Z W : V →L[ℝ] V}
variable {d : Aligned H Y U}
variable {η : Axes (fullGroup H.horizontal) T U → ℝ} {a : Adjusts d F}
variable {u₁ v₁ : Vec M} {l : Dual ℂ (Vec M)}
open Stratified
variable {f g z : Free (Vec V)} {P₁ : Gauge H 1} {B₂ : Vec (Chain L 2)} {C₃ : Vec (Chain L 3)}
variable {x y : Vec V} {s : ℂ}


variable {r₀ : Relations H q}

theorem weight_lift (a : Absolute H) (h : K.Highest μ ρ) (w : Eig K.hor μ x) (n : x ≠ 0)
    (t : Eig (axis K q) θ r₀) :
    ∃ z : source H q, (smaller H q).mkQ z = r₀ ∧
      z.val ∈ Submodule.span ℂ {f | Formula K μ x q (q • μ - θ) f} := by
  let D := fun f : Free (Vec V) => ∃ v : source H q, (smaller H q).mkQ v = r₀ ∧ v.val = f
  have step (i : ι) (z : ℂ) (d : (label q μ (q • μ - θ) i : ℂ) - z ≠ 0)
      (u : Free (Vec V)) (k : D u) :
      D (((label q μ (q • μ - θ) i : ℂ)-z)⁻¹ • (freeAxis K i u - z • u)) := by
    obtain ⟨v,e,rfl⟩ := k
    rw [label,sub_sub_cancel] at d ⊢
    refine ⟨((θ i : ℂ)-z)⁻¹ • (sourceAction H q (K.in_alg i) v - z • v),?_,rfl⟩
    rw [map_smul,map_sub,map_smul,← relAction_mk,e]
    change _ • (axis K q i r₀ - z • r₀) = r₀
    rw [t i,← sub_smul,inv_smul_smul₀ d]
  obtain ⟨v,e⟩ := (smaller H q).mkQ_surjective r₀
  have b : v.val ∈ formulaSpan K μ x q := by rw [formula_span a h w n];exact v.property.2
  obtain ⟨f,s,u,u₁,rfl⟩ := filter_span (Formula K μ x q) (label q μ)
    (fun _ _ m => m.eig w) (fun _ _ z => sub_right_inj.mp z) _ D step b ⟨v,e,rfl⟩
  exact ⟨u,u₁,s⟩

theorem word_witness (a : Absolute H) (h : K.Highest μ ρ) (w : Eig K.hor μ x) (n : x ≠ 0)
    (t : HasWeight K q θ) :
    ∃ f, Formula K μ x q (q • μ - θ) f ∧ f ∉ brackets H := by
  by_contra! p
  obtain ⟨r,z,t⟩ := t
  obtain ⟨u,l,b⟩ := weight_lift a h w n t
  have s : Submodule.span ℂ {f | Formula K μ x q (q • μ - θ) f} ≤
      (brackets H).toSubmodule := Submodule.span_le.mpr p
  exact z (l.symm.trans ((Submodule.Quotient.mk_eq_zero _).mpr (show u ∈ smaller H q from s b)))

theorem HasWeight.loss (t : HasWeight K q θ) (a : Absolute H) (h : K.Highest μ ρ) :
    q • μ - θ ∈ K.cone := by
  obtain ⟨x,w,u⟩ := h.unit
  obtain ⟨_,f,_⟩ := word_witness a h w (fun p => zero_ne_one (by rw [← u,p,map_zero])) t
  exact f.loss

theorem HasWeight.coordinates (t : HasWeight K q θ) (a : Absolute H) (h : K.Highest μ ρ) :
    ∃ b : K.Node → ℕ, (∑ i, b i • i.val) = q • μ - θ :=
  ChamberC.cone_iff.mp (t.loss a h)

end SymbolComplex.Presentation

end QINilpotent.PaperII
