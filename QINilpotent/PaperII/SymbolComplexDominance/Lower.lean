module

public import QINilpotent.PaperII.SymbolComplexOrbit.Summit

/-! A nonzero highest weight in a homology module has a genuine lowering operator. -/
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

theorem kills_of_scalar (p : PolarGroup (fullGroup H.horizontal))
    (h : ∀ X ∈ semisimpleC (fullGroup H.horizontal), dm R X u₁ ∈ ℂ ∙ u₁)
    (v : X' ∈ semisimpleC (fullGroup H.horizontal)) : dm R X' u₁ = 0 := by
  let S := (((dm R).flip u₁).ker.restrictScalars ℝ).comap inc
  have t : derived (alg (fullGroup H.horizontal)) ≤ S := by
    rw [← perfect (closed_alg (closed_full H)) (stable_alg (closed_full H) p)]
    refine derived_le (fun X x Y y => ?_)
    have a : inc X ∈ semisimpleC (fullGroup H.horizontal) := mem_inc.mpr x
    have b : inc Y ∈ semisimpleC (fullGroup H.horizontal) := mem_inc.mpr y
    obtain ⟨r,s⟩ := Submodule.mem_span_singleton.mp (h _ a)
    obtain ⟨t,l⟩ := Submodule.mem_span_singleton.mp (h _ b)
    have z := (diffM (closed_full H) R.ρ).leibnizC (mem_algebra (closed_full H) a)
      (mem_algebra (closed_full H) b) u₁
    change dm R (inc X) (dm R (inc Y) u₁) = dm R (inc Y) (dm R (inc X) u₁) +
      dm R (comm V (inc X) (inc Y)) u₁ at z
    rw [comm_inc,← s,← l,map_smul,map_smul,← s,← l,smul_comm] at z
    change dm R (inc (br X Y)) u₁ = 0
    exact add_left_cancel (z.symm.trans (add_zero _).symm)
  refine sub_induction (motive := fun X => dm R X u₁ = 0) v (fun _ x => t x) ?_ ?_
  · intro X Y a b
    rw [map_add,LinearMap.add_apply,a,b,add_zero]
  intro t X a
  rw [map_smul,LinearMap.smul_apply,a,smul_zero]

theorem Summit.lowers (p : PolarGroup (fullGroup H.horizontal)) (h : K.Summit R θ u₁)
    (v : u₁ ≠ 0) (n : θ ≠ 0) :
    ∃ γ ∈ K.positiveRoots, ∃ X, K.At (-γ) X ∧ dm R X u₁ ≠ 0 := by
  by_contra! e
  have s : semisimpleC (fullGroup H.horizontal) ≤ (ℂ ∙ u₁).comap ((dm R).flip u₁) := by
    apply K.root_span
    intro X x γ r
    change dm R X u₁ ∈ ℂ ∙ u₁
    have a : K.At γ X := ⟨x,r⟩
    by_cases z : X = 0
    · rw [z,map_zero,LinearMap.zero_apply]; exact Submodule.zero_mem _
    rcases lt_trichotomy (γ K.dir) 0 with j|j|j
    · rw [e _ (a.root j z) X (by rwa [neg_neg])]
      exact Submodule.zero_mem _
    · suffices K.cartan ≤ (ℂ ∙ u₁).comap ((dm R).flip u₁) from this (a.neutral j)
      apply Submodule.span_le.mpr
      rintro _ ⟨t,rfl⟩
      change K.modl R t u₁ ∈ ℂ ∙ u₁
      rw [h.wt]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    rw [h.top _ _ a j]
    exact Submodule.zero_mem _
  apply n
  funext t
  have y := kills_of_scalar (R := R) (u₁ := u₁) p (fun _ m => s m) (K.mem t)
  rw [← modl,h.wt] at y
  exact Complex.ofReal_eq_zero.mp ((smul_eq_zero.mp y).resolve_right v)

end ChamberC

end SymbolComplex

end QINilpotent.PaperII
