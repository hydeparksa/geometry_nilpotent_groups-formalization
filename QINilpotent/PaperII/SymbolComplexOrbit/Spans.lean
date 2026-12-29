module

public import QINilpotent.PaperII.SymbolComplexOrbit.Summit

/-! Each infinitesimal derived operator preserves the span of words descending from one highest weight. -/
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
variable {u₁ v₁ : Vec M} {l : Dual ℂ (Vec M)}

namespace ChamberC

inductive Descends (K : ChamberC H ι) (R : Cohomology H n q M) (θ : ι → ℝ) : Vec M → Prop
  | start {x} : K.Summit R θ x → K.Descends R θ x
  | step {Z x} : K.Negative Z → K.Descends R θ x → K.Descends R θ (dm R Z x)

noncomputable def component (K : ChamberC H ι) (R : Cohomology H n q M) (θ : ι → ℝ) :=
  Submodule.span ℂ {z | K.Descends R θ z}

theorem Descends.mem (b : K.Descends R θ u₁) : u₁ ∈ K.component R θ :=
  Submodule.subset_span b

theorem lower_component (a : K.Negative X') (v : u₁ ∈ K.component R θ) :
    dm R X' u₁ ∈ K.component R θ := by
  suffices K.component R θ ≤ (K.component R θ).comap (dm R X') from this v
  exact Submodule.span_le.mpr fun _ h => (Descends.step a h).mem

theorem Summit.action (h : K.Summit R θ u₁) (m : X' ∈ semisimpleC (fullGroup H.horizontal)) :
    dm R X' u₁ ∈ K.component R θ := by
  let S := (K.component R θ).comap ((dm R).flip u₁)
  suffices semisimpleC (fullGroup H.horizontal) ≤ S from this m
  apply K.root_span
  intro X x γ t
  have b := (Descends.start h).mem
  have k : K.At γ X := ⟨x,t⟩
  change dm R X u₁ ∈ K.component R θ
  rcases lt_trichotomy (γ K.dir) 0 with p|p|p
  · exact lower_component ⟨x,_,p,t K.dir⟩ b
  · suffices Submodule.span ℂ (range K.axis) ≤ S from this (k.neutral p)
    apply Submodule.span_le.mpr
    rintro _ ⟨y,rfl⟩
    change K.modl R y u₁ ∈ K.component R θ
    rw [h.wt y]
    exact Submodule.smul_mem _ _ b
  rw [h.top _ _ k p]
  exact Submodule.zero_mem _

theorem component_stable (m : X' ∈ semisimpleC (fullGroup H.horizontal))
    (v : u₁ ∈ K.component R θ) : dm R X' u₁ ∈ K.component R θ := by
  suffices K.component R θ ≤ (K.component R θ).comap (dm R X') from this v
  apply Submodule.span_le.mpr
  intro x t
  change K.Descends R θ x at t
  change dm R X' x ∈ K.component R θ
  induction t generalizing X' with
  | start k => exact k.action m
  | @step Z y s _ p =>
    rw [show dm R X' (dm R Z y) = _ from (diffM _ _).leibnizC
      (mem_algebra (closed_full H) m) (mem_algebra (closed_full H) s.1) y]
    exact Submodule.add_mem _ (lower_component s (p m)) (p (semi_br (closed_full H) m s.1))

theorem High.separate (t : K.High R σ l) (v : u₁ ∈ K.component R θ) (p : l u₁ ≠ 0) : σ = θ := by
  by_contra z
  apply p
  suffices K.component R θ ≤ l.ker from this v
  apply Submodule.span_le.mpr
  intro x b
  change K.Descends R θ x at b
  change l x = 0
  cases b with
  | start h => exact of_not_not fun n => z (h.wt.pair t.wt n).symm
  | step h _ => exact t.top _ h _

end ChamberC

end SymbolComplex

end QINilpotent.PaperII
