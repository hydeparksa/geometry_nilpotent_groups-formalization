module

public import QINilpotent.PaperII.SymbolPresentationDescent.Image

/-! An equivariant quotient with no fixed vectors only has to kill nontrivial generating weights. -/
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
    {H : Stratified e D i c} {j k r q : ℕ}
    {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {X' Y' : Vec (V →L[ℝ] V)}
variable {ι : Type*} {σ θ κ δ ν μ : ι → ℝ}
variable {K : ChamberC H ι} {ρ : Dual ℂ (Vec V)} {R : Cohomology H 1 q M}
variable {T U : Submodule ℝ (V →L[ℝ] V)} {Y : T}
    {β γ : Axes (fullGroup H.horizontal) T U → ℝ}
variable {η : Axes (fullGroup H.horizontal) T U → ℝ}
open Stratified
variable {f g z : Free (Vec V)}
variable {x y : Vec V}

variable {J₀ : LieIdeal ℂ (Free (Vec V))}


variable (a : Absolute H) (s : Stable H J₀) (v : WithoutFixed H J₀)
include a s v

theorem ideal_le (p : PolarGroup (fullGroup H.horizontal)) (b : K.Hermitian)
    (h : K.Highest μ ρ) (w : Eig K.hor μ x) (n : x ≠ 0)
    (test : ∀ q θ, Highest K q θ →
      Submodule.span ℂ {f | Formula K μ x q (q • μ - θ) f} ≤ J₀.toSubmodule) :
    ideal H ≤ J₀ := by
  have t (q : ℕ) : source H q ≤ J₀.toSubmodule := by
    induction q using Nat.strong_induction_on with
    | ind q ih =>
      have u : image H J₀ q = ⊤ := by
        refine relations_test p b _ (fun _ m _ z => image_stable s m z) (image_fixed v ih) ?_
        intro θ m z e
        obtain ⟨f,rfl,l⟩ := weight_lift a h w n e
        exact (mem_image ih f).mpr (test q θ m l)
      intro f l
      exact (mem_image ih ⟨f,l⟩).mp (by rw [u]; trivial)
  exact fun _ u => components J₀.toSubmodule (fun j => t j (proj_source u j))

theorem simple_ideal_le [IsIsometricSMul G G] (d : Aligned H Y U) (bad : ¬ globalAffinity D)
    (h : d.K.Highest η ρ) (w : Eig d.K.hor η x) (n : x ≠ 0)
    (b : Full H k) (t : Required d.K η x k (ideal H).toSubmodule)
    (u : Required d.K η x k J₀.toSubmodule) : ideal H ≤ J₀ := by
  refine ideal_le a s v d.chamber.polar d.hermitian h w n ?_
  intro q γ m
  obtain ⟨rfl,j,l⟩ := highest_degree d a bad h w n b t m
  exact u.contains d.chamber.polar d.hermitian j l

end SymbolComplex.Presentation

end QINilpotent.PaperII
