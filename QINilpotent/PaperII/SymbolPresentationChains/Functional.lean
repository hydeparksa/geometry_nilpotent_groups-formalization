module

public import QINilpotent.PaperII.SymbolPresentationChains.Jacobi
public import QINilpotent.PaperII.SymbolPresentationChains.Alternating

/-! A functional annihilating the brackets with the defining ideal gives a closed form on the target. -/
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

variable {φ : Dual ℂ (Free (Vec V))}

structure Represents (H : Stratified e D i c) (φ : Dual ℂ (Free (Vec V)))
    (l : Dual ℂ (Vec (Chain L 2))) : Prop where
  read : ∀ f g, l (pair (evaluate H f) (evaluate H g)) = φ ⁅f,g⁆

theorem Represents.closed {l : Dual ℂ (Vec (Chain L 2))} (r : Represents H φ l) : Closed e l := by
  intro x y z
  obtain ⟨f,rfl⟩ := eval_onto H x
  obtain ⟨g,rfl⟩ := eval_onto H y
  obtain ⟨h,rfl⟩ := eval_onto H z
  rw [← eval_lie,← eval_lie,← eval_lie,r.read,r.read,r.read,leibniz_lie,map_add]

omit [FiniteDimensional ℝ L] in
theorem independent_lifts (k : ∀ w ∈ brackets H, φ w = 0)
    {f' g' : Free (Vec V)} (u : evaluate H f' = evaluate H f) (v : evaluate H g' = evaluate H g) :
    φ ⁅f',g'⁆ = φ ⁅f,g⁆ := by
  have x : f'-f ∈ ideal H := mem_ideal.mpr (by rw [map_sub,u,sub_self])
  have y : g'-g ∈ ideal H := mem_ideal.mpr (by rw [map_sub,v,sub_self])
  have t := k _ (bracket_mem x g')
  rw [lie_sub,map_sub,← lie_skew g' f',← lie_skew g' f,map_neg,map_neg,
    sub_eq_zero,neg_inj] at t
  have s := k _ (bracket_mem y f)
  rw [lie_sub,map_sub,sub_eq_zero] at s
  exact t.trans s

theorem represents (k : ∀ w ∈ brackets H, φ w = 0) : ∃ l, Represents H φ l := by
  obtain ⟨s,r⟩ := (evaluate H).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (eval_onto H))
  let b := LinearMap.mk₂ ℂ (fun x y => φ ⁅s x,s y⁆)
    (by intros;rw [map_add,add_lie,map_add])
    (by intros;rw [map_smul,smul_lie,map_smul])
    (by intros;rw [map_add,lie_add,map_add])
    (by intros;rw [map_smul,lie_smul,map_smul])
  obtain ⟨l,h⟩ := functional b (fun x => by
    change φ ⁅s x,s x⁆ = 0
    rw [lie_self,map_zero])
  refine ⟨l,⟨fun f g => ?_⟩⟩
  rw [h]
  exact independent_lifts k (f' := s (evaluate H f)) (g' := s (evaluate H g))
    (LinearMap.congr_fun r _) (LinearMap.congr_fun r _)

end SymbolComplex.Presentation

end QINilpotent.PaperII
