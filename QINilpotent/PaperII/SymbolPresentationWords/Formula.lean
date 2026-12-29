module

public import QINilpotent.PaperII.SymbolPresentationWeight.Theorem
public import QINilpotent.PaperII.SymbolComplexCoordinates.Cone

/-! Lie monomials with a specified loss in the free algebra. -/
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


inductive Formula (K : ChamberC H ι) (μ : ι → ℝ) (x : Vec V) :
    ℕ → (ι → ℝ) → Free (Vec V) → Prop
  | start {τ u₂} : K.Tagged μ x τ u₂ → Formula K μ x 1 (μ-τ) (generator _ u₂)
  | node {j₁ j₂ σ₁ σ₂ f₁ f₂} : Formula K μ x j₁ σ₁ f₁ → Formula K μ x j₂ σ₂ f₂ →
      Formula K μ x (j₁+j₂) (σ₁+σ₂) ⁅f₁,f₂⁆

theorem Formula.mono (a : Formula K μ x q δ f) : Monomial (Vec V) q f := by
  induction a with
  | start => exact .single _
  | node _ _ i j => exact .bracket i j

theorem Formula.loss (a : Formula K μ x q δ f) : δ ∈ K.cone := by
  induction a with
  | start t => exact t.loss
  | node _ _ i j => exact K.cone.add_mem i j

noncomputable abbrev freeAxis (K : ChamberC H ι) (t : ι) :=
  freeAction H (K.axis t)

theorem Formula.eig (a : Formula K μ x q δ f) (w : Eig K.hor μ x) :
    Eig (freeAxis K) (label q μ δ) f := by
  induction a with
  | start t =>
    rw [label,one_smul,sub_sub_cancel]
    exact (t.eig w).image (generator _) (fun _ _ => (free_generator _ _ _).symm)
  | @node j k δ σ f g _ _ u v =>
    rw [label_add]
    intro t
    rw [show freeAxis K t ⁅f,g⁆ = ⁅freeAxis K t f,g⁆ + ⁅f,freeAxis K t g⁆ from
      free_bracket _ _ _ _,u t,v t,smul_lie,lie_smul,← add_smul,Pi.add_apply,Complex.ofReal_add]

noncomputable def formulaSpan (K : ChamberC H ι) (μ : ι → ℝ) (x : Vec V) (q : ℕ) :=
  Submodule.span ℂ {z | ∃ δ, Formula K μ x q δ z}

theorem formula_bracket (a : f ∈ formulaSpan K μ x j) (b : g ∈ formulaSpan K μ x k) :
    ⁅f,g⁆ ∈ formulaSpan K μ x (j+k) := by
  induction a using Submodule.span_induction with
  | zero => rw [zero_lie];exact Submodule.zero_mem _
  | add u v _ _ p q => rw [add_lie];exact Submodule.add_mem _ p q
  | smul t u _ p => rw [smul_lie];exact Submodule.smul_mem _ _ p
  | mem u h =>
    induction b using Submodule.span_induction with
    | zero => rw [lie_zero];exact Submodule.zero_mem _
    | add z v _ _ p q => rw [lie_add];exact Submodule.add_mem _ p q
    | smul t z _ p => rw [lie_smul];exact Submodule.smul_mem _ _ p
    | mem v t =>
      obtain ⟨_,u⟩ := h
      obtain ⟨_,v⟩ := t
      exact Submodule.subset_span ⟨_,u.node v⟩

theorem formula_span (a : Absolute H) (h : K.Highest μ ρ) (w : Eig K.hor μ x) (n : x ≠ 0)
    (q : ℕ) : formulaSpan K μ x q = part (Vec V) q := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨δ,f⟩
    exact f.mono.mem
  apply Submodule.span_le.mpr
  intro f v
  change Monomial (Vec V) q f at v
  induction v with
  | single u =>
    suffices K.words μ x ≤ (formulaSpan K μ x 1).comap (generator _) from
      this (show u ∈ K.words μ x by rw [ChamberC.words_span a (h.maximal a) w n]; trivial)
    apply Submodule.span_le.mpr
    rintro _ ⟨_,s⟩
    exact Submodule.subset_span ⟨_,Formula.start s⟩
  | bracket _ _ u v => exact formula_bracket u v

end SymbolComplex.Presentation

end QINilpotent.PaperII
