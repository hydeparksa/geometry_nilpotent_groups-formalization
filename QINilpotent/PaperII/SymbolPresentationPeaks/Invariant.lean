module

public import QINilpotent.PaperII.SymbolPresentationWords.Theorem

/-! A highest vector of weight zero is invariant under the derived algebra. -/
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

theorem summit_fixed (t : K.Summit R 0 u₁) (n : u₁ ≠ 0)
    (v : X' ∈ semisimpleC (fullGroup H.horizontal)) : dm R X' u₁ = 0 := by
  let L := ((dm R).flip u₁).ker
  have axes : K.cartan ≤ L := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    change K.modl R i u₁ = 0
    rw [t.wt i,Pi.zero_apply,Complex.ofReal_zero,zero_smul]
  suffices semisimpleC (fullGroup H.horizontal) ≤ L from this v
  apply K.root_span
  intro X h σ a
  have r : K.At σ X := ⟨h,a⟩
  rcases lt_trichotomy (σ K.dir) 0 with l|l|l
  · change dm R X u₁ = 0
    by_contra z
    have d : X ≠ 0 := fun f => z (by rw [f,map_zero,LinearMap.zero_apply])
    have m : K.At (- -σ) X := by rwa [neg_neg]
    have w := (ChamberC.summit_expectation p b t n m d (neg_pos.mpr l)).2 z
    have s : dm R (ChamberC.rootH X) u₁ = 0 := axes (m.cartan p b)
    rw [ChamberC.expectation,LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.flip_apply,
      s,map_zero,smul_zero,Complex.zero_re] at w
    exact w.false
  · exact axes (r.neutral l)
  exact t.top _ _ r l

omit b in
/-- Stability is inherited by the orthogonal complement. -/
theorem orth_stable (R : Cohomology H 1 q M)
    (a : ∀ X ∈ semisimpleC (fullGroup H.horizontal), ∀ u ∈ S, dm R X u ∈ S)
    (m : X' ∈ semisimpleC (fullGroup H.horizontal)) (u : u₁ ∈ (euclid M).orth S) :
    dm R X' u₁ ∈ (euclid M).orth S := by
  intro v t
  rw [← starOp_starOp X',← dm_adj]
  exact u _ (a _ (starOp_mem (closed_full H) p m) v t)

end SymbolComplex.Presentation

end QINilpotent.PaperII
