module

public import QINilpotent.PaperII.SymbolComplexTwist.Higher

/-! Infinitesimal invariance of a complex subspace implies invariance under the real identity component. -/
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

omit [FiniteDimensional ℝ M] in
noncomputable def stabiliser (S : Submodule ℂ (Vec M)) : Submodule ℝ (M →L[ℝ] M) where
  carrier := {A | ∀ z ∈ S, base A.toLinearMap z ∈ S}
  zero_mem' := by
    intro z _
    change LinearMap.baseChange ℂ (0 : End ℝ M) z ∈ S
    rw [LinearMap.baseChange_zero,LinearMap.zero_apply]
    exact S.zero_mem
  add_mem' := by
    intro A B h k z t
    change LinearMap.baseChange ℂ (A.toLinearMap + B.toLinearMap) z ∈ S
    rw [LinearMap.baseChange_add,LinearMap.add_apply]
    exact S.add_mem (h z t) (k z t)
  smul_mem' := by
    intro r A h z t
    change LinearMap.baseChange ℂ (r • A.toLinearMap) z ∈ S
    rw [LinearMap.baseChange_smul,LinearMap.smul_apply,cast_smul]
    exact S.smul_mem _ (h z t)

omit [FiniteDimensional ℝ M] in
theorem stabiliser_mul {S : Submodule ℂ (Vec M)} {A B : M →L[ℝ] M}
    (a : A ∈ stabiliser S) (b : B ∈ stabiliser S) : A*B ∈ stabiliser S := by
  intro z t
  change base (A.toLinearMap.comp B.toLinearMap) z ∈ S
  rw [base_comp]
  exact a _ (b z t)

theorem principal_stable (R : Cohomology H n q M) (S : Submodule ℂ (Vec M))
    (h : ∀ X ∈ alg (fullGroup H.horizontal), ∀ z ∈ S, dm R (inc X) z ∈ S)
    (u : A' ∈ MatrixGroup.principal (fullGroup H.horizontal)) :
    ∀ z ∈ S, base (actM R.ρ A') z ∈ S := by
  suffices R.ρ.act A' ∈ stabiliser S from this
  refine (closed_full H).generate (P := fun B => R.ρ.act B ∈ stabiliser S) ?_ ?_ u
  · rw [R.ρ.one]
    intro z v
    have e : base (1 : M →L[ℝ] M).toLinearMap = LinearMap.id :=
      base_ext (fun _ => rfl)
    rwa [e,LinearMap.id_apply]
  intro B b m X x r
  rw [R.ρ.mul (principal_sub _ b) ((closed_full H).line x r),R.ρ.line (closed_full H) x]
  refine right_flow_mem m (fun C c => stabiliser_mul c ?_) r
  intro z v
  have t := h X x z v
  rw [dm,Diff.dc_inc] at t
  exact t

end SymbolComplex

end QINilpotent.PaperII
