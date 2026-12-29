module

public import QINilpotent.PaperII.SymbolComplexDominance.Lower

/-! A dominant linear functional lying in the negative root cone vanishes on the Cartan. -/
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

variable (p : PolarGroup (fullGroup H.horizontal)) (h : K.Hermitian)
    (b : Dual ℂ (Vec (V →L[ℝ] V))) (m : ∀ γ X, K.At (-γ) X → X ≠ 0 →
      0 < γ K.dir → 0 ≤ (b (rootH X)).re)

include p h m

theorem dual_cone (t : δ ∈ K.cone) :
    ∃ D ∈ K.cartan, 0 ≤ (b D).re ∧ ∀ j, (hilbert V).h D (K.axis j) = (δ j : ℂ) := by
  induction t using AddSubmonoid.closure_induction with
  | mem γ v =>
    obtain ⟨r,X,n,u⟩ := v
    exact ⟨_,u.cartan p h,m _ _ u n r,fun j => by
      rw [← RealPair.h_sym,u.root_value n,Complex.conj_ofReal]⟩
  | zero =>
    exact ⟨0,K.cartan.zero_mem,by simp,fun _ => by simp [RealPair.h_zero]⟩
  | add α β _ _ a d =>
    obtain ⟨X,x,r,t⟩ := a
    obtain ⟨Y,y,s,u⟩ := d
    refine ⟨_,K.cartan.add_mem x y,?_,?_⟩
    · rw [map_add,Complex.add_re]
      exact add_nonneg r s
    intro j
    rw [RealPair.h_add,LinearMap.add_apply,t,u,Pi.add_apply,Complex.ofReal_add]

theorem dominant_zero (t : δ ∈ K.cone) (k : ∀ j, b (K.axis j) + (δ j : ℂ) = 0)
    (v : X' ∈ K.cartan) : b X' = 0 := by
  obtain ⟨D,r,y,f⟩ := dual_cone p h b m t
  have z : K.cartan ≤ (b + (hilbert V).h D).ker := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    change (b + (hilbert V).h D) (K.axis i) = 0
    rw [LinearMap.add_apply,f,k]
  have e := LinearMap.mem_ker.mp (z r)
  rw [LinearMap.add_apply] at e
  have d : D = 0 := by
    by_contra n
    exact (add_pos_of_nonneg_of_pos y ((hilbert V).h_pos n)).ne' (by rw [← Complex.add_re,e]; rfl)
  rw [d,RealPair.h_zero,add_zero] at z
  exact z v

end ChamberC

end SymbolComplex

end QINilpotent.PaperII
