module

public import QINilpotent.PaperII.SymbolComplexDominance.Cone
public import QINilpotent.PaperII.SymbolComplexDominance.Expectation

/-! Moving to a higher degree without increasing the loss cannot reach a trivial weight. -/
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

theorem Summit.higher (p : PolarGroup (fullGroup H.horizontal)) (her : K.Hermitian)
    (a : Absolute H) (h : K.Highest μ ρ) (r : K.Summit R θ u₁) (v : u₁ ≠ 0) (n : θ ≠ 0)
    (l : q ≤ j) (t : (q • μ - θ) - (j • μ - σ) ∈ K.cone) : σ ≠ 0 := by
  intro z
  subst σ
  rw [sub_zero] at t
  obtain ⟨x,e,k⟩ := h.unit
  have g : x ≠ 0 := fun u => zero_ne_one (by rwa [u,map_zero] at k)
  let c : ℝ := (j : ℝ) - q
  have m : 0 ≤ c := sub_nonneg.mpr (Nat.cast_le.mpr l)
  let b := expectation (dm R) u₁ + (c : ℂ) • expectation (dv H) x
  have val (X) : (b X).re = (expectation (dm R) u₁ X).re +
      c * (expectation (dv H) x X).re := by
    unfold b
    rw [LinearMap.add_apply,LinearMap.smul_apply,Complex.add_re,smul_eq_mul,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  have dom (γ X) (w : K.At (-γ) X) (u : X ≠ 0) (y : 0 < γ K.dir) :
      0 ≤ (b (rootH X)).re := by
    rw [val]
    exact add_nonneg (summit_expectation p her r v w u y).1
      (mul_nonneg m (horizontal_nonneg p her (h.maximal a) e w y))
  have axis (i) : b (K.axis i) + (((q • μ - θ) - j • μ) i : ℂ) = 0 := by
    unfold b c
    rw [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
      expectation_eigen (dm R) v (r.wt i),expectation_eigen (dv H) g (e i)]
    rw [Pi.sub_apply,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply]
    simp only [nsmul_eq_mul,Complex.ofReal_sub,Complex.ofReal_mul,
      Complex.ofReal_natCast]
    ring
  obtain ⟨γ,w,X,u,y⟩ := r.lowers p v n
  have q : X ≠ 0 := fun z => y (by rw [z,map_zero,LinearMap.zero_apply])
  have y₁ := (summit_expectation p her r v u q w.1).2 y
  have y₂ := horizontal_nonneg p her (h.maximal a) e u w.1
  have pos : 0 < (b (rootH X)).re := by rw [val];exact add_pos_of_pos_of_nonneg y₁ (mul_nonneg m y₂)
  rw [dominant_zero p her b dom t axis (u.cartan p her)] at pos
  exact lt_irrefl _ pos

end ChamberC

end SymbolComplex

end QINilpotent.PaperII
