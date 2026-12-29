module

public import QINilpotent.PaperII.SymbolComplexOrbit.Centre
public import QINilpotent.PaperII.SymbolComplexRigidity.Theorem

/-! A full-group orbit of a highest row and its matrix coefficients. -/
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

noncomputable def orbit (R : Cohomology H n q M) (l : Dual ℂ (Vec M)) :=
  Submodule.span ℂ {w | ∃ A ∈ operators (fullGroup H.horizontal),
    row (l.comp (base (actM R.ρ A))) = w}

theorem orbit_mem (R : Cohomology H n q M) (l : Dual ℂ (Vec M)) : row l ∈ orbit R l := by
  refine Submodule.subset_span ⟨_,one_mem _,?_⟩
  apply LinearMap.ext
  intro x
  rw [row_apply,LinearMap.comp_apply,base_inc,actM,R.ρ.one,row_apply]
  rfl

theorem stable_orbit (R : Cohomology H n q M) (l : Dual ℂ (Vec M)) : R.Stable (orbit R l) := by
  intro A a w v
  induction v using Submodule.span_induction with
  | zero =>
    rw [LinearMap.zero_comp]
    exact Submodule.zero_mem _
  | add v w _ _ p q =>
    rw [LinearMap.add_comp]
    exact Submodule.add_mem _ p q
  | smul t v _ p =>
    rw [LinearMap.smul_comp]
    exact Submodule.smul_mem _ _ p
  | mem w s =>
    obtain ⟨B,b,rfl⟩ := s
    refine Submodule.subset_span ⟨_,operators_mul b a,?_⟩
    apply LinearMap.ext
    intro x
    rw [row_apply,LinearMap.comp_apply,act_mul R.ρ b a,base_inc,LinearMap.comp_apply,row_apply]
    rfl

theorem moves_orbit (t : K.High R θ l) (n : θ ≠ 0) : MovesC R (orbit R l) := by
  obtain ⟨j,e⟩ := Function.ne_iff.mp n
  obtain ⟨z,u⟩ := DFunLike.ne_iff.mp t.ne
  refine ⟨_,K.mem j,l,orbit_mem R l,z,?_⟩
  rw [← ChamberC.modl,t.wt]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr e) u

theorem orbit_hit {f : Dual ℂ (Vec M)} (v : row f ∈ orbit R l) (u : f u₁ ≠ 0) :
    ∃ B ∈ operators (fullGroup H.horizontal), l (base (actM R.ρ B) u₁) ≠ 0 := by
  by_contra! h
  let P : (M →ₗ[ℝ] ℂ) →ₗ[ℂ] ℂ := (LinearMap.applyₗ u₁).comp
    (LinearMap.liftBaseChangeEquiv ℂ).toLinearMap
  have t : orbit R l ≤ P.ker := by
    refine Submodule.span_le.mpr ?_
    rintro w ⟨A,a,rfl⟩
    change extC (row (l.comp (base (actM R.ρ A)))) u₁ = 0
    rw [extC_row,LinearMap.comp_apply,h A a]
  have z : extC (row f) u₁ = 0 := t v
  exact u (by rwa [extC_row] at z)

theorem Aligned.related (d : Aligned H Y U) {f : Dual ℂ (Vec M)}
    (t : d.K.High R γ l) (v : row f ∈ orbit R l) (m : d.K.High R β f) :
    ∃ B, ∃ a : Adjusts d B, a.Preserves ∧ γ = a.twist β := by
  obtain ⟨z,rfl⟩ := (euclid M).h_onto f
  have n : z ≠ 0 := fun p => m.ne (by rw [p,RealPair.h_zero])
  obtain ⟨A,p,q⟩ := orbit_hit v ((euclid M).h_ne n)
  exact d.orbit_match t (m.summit d.chamber.polar d.hermitian) p q

end SymbolComplex

end QINilpotent.PaperII
