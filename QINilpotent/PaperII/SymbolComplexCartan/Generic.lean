module

public import QINilpotent.PaperII.SymbolComplexCartan.Centraliser

/-! A regular perturbation preserving each strict comparison at the split direction. -/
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
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {X B P : V →L[ℝ] V}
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
variable (t : Torus G₀ T) (s : CompactTorus G₀ T U) (cl : ClosedGroup G₀) (pol : PolarGroup G₀)

section
variable {F : Type*} [AddCommGroup F] [Module ℝ F]

theorem refine_direction {s : Set (F →ₗ[ℝ] ℝ)} (hs : s.Finite) (Y : F) :
    ∃ Z : F, ∀ μ ∈ s, ∀ ν ∈ s, (μ Z = ν Z → μ = ν) ∧ (ν Y < μ Y → ν Z < μ Z) := by
  obtain ⟨H,d⟩ := generic_direction hs
  have v : ∀ᶠ t : ℝ in 𝓝 0, ∀ μ ∈ s, ∀ ν ∈ s, ν Y < μ Y → ν (Y + t • H) < μ (Y + t • H) := by
    refine (eventually_all_finite hs).mpr (fun μ _ => (eventually_all_finite hs).mpr (fun ν _ => ?_))
    by_cases h : ν Y < μ Y
    · have c (w : F →ₗ[ℝ] ℝ) : Continuous (fun t : ℝ => w Y + t * w H) :=
        continuous_const.add (continuous_id.mul continuous_const)
      have a := (c ν).continuousAt.eventually_lt (c μ).continuousAt
        (show ν Y + 0 * ν H < μ Y + 0 * μ H by simpa)
      filter_upwards [a] with t ht _
      simpa only [map_add,map_smul,smul_eq_mul] using ht
    exact .of_forall fun _ u => (h u).elim
  obtain ⟨t,a,b⟩ := ((v.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and
    self_mem_nhdsWithin).exists
  refine ⟨Y + t • H,fun μ m ν n => ⟨?_,a _ m _ n⟩⟩
  intro e
  have l := le_antisymm (not_lt.mp (fun h => (a _ m _ n h).ne e.symm))
    (not_lt.mp (fun h => (a _ n _ m h).ne e))
  rw [map_add,map_add,map_smul,map_smul,l,smul_eq_mul,smul_eq_mul] at e
  exact d (mem_insert_of_mem _ m) (mem_insert_of_mem _ n)
    (mul_left_cancel₀ (show 0 < t from b).ne' (add_left_cancel e))

variable {W : Type*} [AddCommGroup W] [Module ℂ W] [Module ℝ W] [IsScalarTower ℝ ℂ W]

theorem weight_linear (A : F →ₗ[ℝ] End ℂ W) {γ : F → ℝ} {w : W}
    (m : Eig A γ w) (n : w ≠ 0) : ∃ α : F →ₗ[ℝ] ℝ, ⇑α = γ := by
  refine ⟨⟨⟨γ,?_⟩,?_⟩,rfl⟩
  · intro u v
    apply Complex.ofReal_injective
    apply smul_left_injective ℂ n
    change (γ (u+v) : ℂ) • w = ((γ u + γ v : ℝ) : ℂ) • w
    rw [Complex.ofReal_add,add_smul,← m,← m,← m,map_add,LinearMap.add_apply]
  intro r v
  apply Complex.ofReal_injective
  apply smul_left_injective ℂ n
  change (γ (r • v) : ℂ) • w = ((r * γ v : ℝ) : ℂ) • w
  rw [Complex.ofReal_mul,mul_smul,← m,← m,map_smul,LinearMap.smul_apply,cast_smul]

end

theorem axis_direction (H : Stratified e D i c)
    (f : Spectrum (fun z => dv H (axisMap G₀ T U z))) (Y : Axes G₀ T U) :
    ∃ Z, ∀ j k, (f.wt j Z = f.wt k Z → f.wt j = f.wt k) ∧
      (f.wt k Y < f.wt j Y → f.wt k Z < f.wt j Z) := by
  choose w hw using fun j => weight_linear
    (((dv H).restrictScalars ℝ).comp (axisMap G₀ T U)) (f.eig j) (f.basis.ne_zero j)
  obtain ⟨Z,h⟩ := refine_direction (finite_range w) Y
  refine ⟨Z,fun j k => ?_⟩
  rw [← hw j,← hw k]
  obtain ⟨a,b⟩ := h _ (mem_range_self j) _ (mem_range_self k)
  exact ⟨fun v => congrArg DFunLike.coe (a v),b⟩

end SymbolComplex

end QINilpotent.PaperII
