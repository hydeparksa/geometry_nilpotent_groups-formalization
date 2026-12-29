module

public import QINilpotent.PaperII.SymbolPresentationPeaks.Existence

/-! Testing generation on fixed vectors and nontrivial highest relation weights. -/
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
    {u v : V}
    {A : L →L[ℝ] L} {X B P : V →L[ℝ] V}
variable {x' y' : Vec L} {u' v' : Vec V}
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
variable {η : Axes (fullGroup H.horizontal) T U → ℝ}
variable {u₁ v₁ : Vec M} {l : Dual ℂ (Vec M)}
open Stratified
variable {f g z : Free (Vec V)} {P₁ : Gauge H 1} {B₂ : Vec (Chain L 2)} {C₃ : Vec (Chain L 3)}
variable {x y : Vec V} {s : ℂ}

variable (p : PolarGroup (fullGroup H.horizontal)) (b : K.Hermitian)
    {S : Submodule ℂ (Vec M)}

include p b

theorem relations_test (D : Submodule ℂ (Relations H q))
    (stable : ∀ X, ∀ h : X ∈ semisimpleC (fullGroup H.horizontal), ∀ z ∈ D,
      relAction H q (mem_algebra (closed_full H) h) z ∈ D)
    (fixed : ∀ z, (∀ X, ∀ h : X ∈ semisimpleC (fullGroup H.horizontal),
      relAction H q (mem_algebra (closed_full H) h) z = 0) → z ∈ D)
    (highest : ∀ θ, Highest K q θ → ∀ z, Eig (axis K q) θ z → z ∈ D) : D = ⊤ := by
  obtain ⟨M,ng,ip,fd,⟨R⟩⟩ := cohomology p 1 q
  obtain ⟨P⟩ := projection p (kernel_stable H 1)
  let S := D.comap (hopf K R P).symm.toLinearMap
  have act (X) (m : X ∈ semisimpleC (fullGroup H.horizontal)) (u) (v : u ∈ S) :
      dm R X u ∈ S := by
    change (hopf K R P).symm (dm R X u) ∈ D
    rw [hopf_symm_action K R P (mem_algebra (closed_full H) m)]
    exact stable X m _ v
  by_contra v
  have z : S ≠ ⊤ := by
    intro w
    apply v
    refine top_unique fun r _ => ?_
    have l : (hopf K R P).symm (hopf K R P r) ∈ D :=
      show hopf K R P r ∈ S by rw [w];trivial
    rwa [LinearEquiv.symm_apply_apply] at l
  obtain ⟨θ,u,n,d,t⟩ := summit_outside p K R act z
  apply n
  change (hopf K R P).symm u ∈ D
  by_cases y : θ = 0
  · subst θ
    refine fixed _ (fun X h => ?_)
    rw [← hopf_symm_action,summit_fixed p b t d h]
    exact (hopf K R P).symm.map_zero
  have w : Eig (axis K q) θ ((hopf K R P).symm u) :=
    t.wt.image (hopf K R P).symm.toLinearMap (fun j => hopf_symm_action K R P (K.in_alg j))
  refine highest θ ⟨y,_,(map_ne_zero_iff _ (hopf K R P).symm.injective).mpr d,w,?_⟩ _ w
  intro σ X h k
  rw [← hopf_symm_action,t.top _ _ h k]
  exact (hopf K R P).symm.map_zero

end SymbolComplex.Presentation

end QINilpotent.PaperII
