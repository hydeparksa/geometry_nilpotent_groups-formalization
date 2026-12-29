module

public import QINilpotent.PaperII.SymbolPresentationWords.Lift

/-! A nonzero word of loss zero is the highest generator. -/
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


theorem loss_zero_of_sum (a : δ ∈ K.cone) (b : σ ∈ K.cone) (e : δ+σ = 0) : δ = 0 := by
  by_contra v
  have t := add_pos_of_pos_of_nonneg (ChamberC.cone_pos a v) (ChamberC.cone_nonneg b)
  exact t.ne' (congrFun e _)

theorem tagged_zero (f : K.Tagged μ x θ y) (e : μ - θ = 0) : y = x := by
  cases f with
  | start => rfl
  | @step τ y δ Z t u _ =>
    rw [show μ-(τ-δ) = δ+(μ-τ) by abel] at e
    have z := loss_zero_of_sum (AddSubmonoid.subset_closure u) t.loss e
    exact (u.1.ne' (congrFun z _)).elim

theorem tagged_simple (p : PolarGroup (fullGroup H.horizontal)) (b : K.Hermitian)
    (f : K.Tagged μ x θ y) (e : K.Simple (μ - θ)) :
    ∃ Z, K.At (-(μ-θ)) Z ∧ y = dv H Z x := by
  cases f with
  | start =>
    rw [sub_self] at e
    exact (lt_irrefl _ e.1.1).elim
  | @step τ y δ Z t u m =>
    have d := (e.split p b t.loss (AddSubmonoid.subset_closure u) (by abel)).resolve_right
      (fun z => u.1.ne' (congrFun z _))
    have v := sub_eq_zero.mp d
    rw [tagged_zero t d,← v,sub_sub_cancel]
    exact ⟨Z,m,rfl⟩

theorem Formula.zero (v : Formula K μ x q δ f) (s : δ = 0) :
    f = 0 ∨ q = 1 ∧ f = generator _ x := by
  induction v with
  | start u => exact Or.inr ⟨rfl,by rw [tagged_zero u s]⟩
  | @node j k δ σ f g a b i l =>
    left
    rcases i (loss_zero_of_sum a.loss b.loss s) with rfl|⟨_,rfl⟩
    · rw [zero_lie]
    rcases l (loss_zero_of_sum b.loss a.loss ((add_comm _ _).trans s)) with rfl|⟨_,rfl⟩
    · rw [lie_zero]
    rw [lie_self]

end SymbolComplex.Presentation

end QINilpotent.PaperII
