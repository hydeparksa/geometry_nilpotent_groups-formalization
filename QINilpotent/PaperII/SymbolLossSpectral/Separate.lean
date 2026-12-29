module

public import QINilpotent.PaperII.SymbolLossOrbit.Subspace

/-! A finite interpolation in the grading and torus actions extracts one bidegree and preserves every common invariant subspace. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolLoss
open SymbolTest
open Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped RealInnerProductSpace InnerProduct ContDiff

universe uv
variable {G L : Type*} {V : Type uv} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β δ κ : T →ₗ[ℝ] ℝ}
    {n j k r q : ℕ} {u v : V} {x y : L} {C : Chain L n} {B : Chain L (n+1)}
    {b₁ : V ≃ₗ[ℝ] V} {A₁ : L →L[ℝ] L}
variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {r s : M} {w : M →ₗ[ℝ] ℂ} {S : Submodule ℂ (M →ₗ[ℝ] ℂ)}
    {R : Cohomology H 1 q M} {d : Line Y μ}
    {X U : V →L[ℝ] V} {B₂ : Chain L 2}

def Graded (H : Stratified e D i c) (μ : T →ₗ[ℝ] ℝ) (E : Submodule ℝ (Chain L n)) :=
  ∀ C ∈ E, pushChain (D.linear e 2) n C ∈ E ∧
    ∀ Z : T, pushChain (toral H μ Z) n C ∈ E

def Preserved (H : Stratified e D i c) (μ : T →ₗ[ℝ] ℝ) (J : End ℝ (Chain L n)) :=
  ∀ E : Submodule ℝ (Chain L n), Graded H μ E → ∀ C ∈ E, J C ∈ E

theorem separate (H : Stratified e D i c) (μ : T →ₗ[ℝ] ℝ) (n : ℕ)
    (t : (j,δ) ≠ (k,κ)) :
    ∃ J : End ℝ (Chain L n), Preserved H μ J ∧
      (∀ B, Pure H μ j δ B → J B = B) ∧ (∀ B, Pure H μ k κ B → J B = 0) ∧
      ∀ p τ B, Pure H μ p τ B → ∃ r : ℝ, J B = r • B := by
  have op : ∃ (A : L →L[ℝ] L) (r s : ℝ), r ≠ s ∧ Preserved H μ (pushChain A n) ∧
      (∀ B, Pure H μ j δ B → pushChain A n B = r • B) ∧
      (∀ B, Pure H μ k κ B → pushChain A n B = s • B) ∧
      ∀ p τ B, Pure H μ p τ B → ∃ r : ℝ, pushChain A n B = r • B := by
    by_cases h : j = k
    · have h' : δ ≠ κ := fun p => t (Prod.ext h p)
      obtain ⟨Z,v⟩ := DFunLike.ne_iff.mp h'
      exact ⟨toral H μ Z,_,_,fun x => v (neg_injective (Real.exp_injective x)),
        fun _ m _ b => (m _ b).2 Z,fun _ b => b.2 Z,fun _ b => b.2 Z,
        fun _ _ _ b => ⟨_,b.2 Z⟩⟩
    exact ⟨D.linear e 2,(2:ℝ)^j,(2:ℝ)^k,
      fun x => h ((pow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).injective x),
      fun _ m _ b => (m _ b).1,fun _ b => ContinuousLinearMap.ext (b.1 2 (by norm_num)),
      fun _ b => ContinuousLinearMap.ext (b.1 2 (by norm_num)),
      fun p _ _ b => ⟨(2:ℝ)^p,ContinuousLinearMap.ext (b.1 2 (by norm_num))⟩⟩
  obtain ⟨A,r,s,d,u,w,v,p⟩ := op
  let J := (r-s)⁻¹ • (pushChain A n + (-s) • (LinearMap.id : End ℝ (Chain L n)))
  have eq (B) (y : ℝ) (b : pushChain A n B = y • B) :
      J B = ((r-s)⁻¹*(y-s)) • B := by
    rw [show J B = (r-s)⁻¹ • (pushChain A n B + (-s) • B) from rfl,b,← add_smul,
      smul_smul,sub_eq_add_neg y]
  refine ⟨J,fun E a C m => E.smul_mem _ (E.add_mem (u _ a _ m) (E.smul_mem _ m)),?_,?_,?_⟩
  · intro B b
    rw [eq _ _ (w _ b),inv_mul_cancel₀ (sub_ne_zero.mpr d),one_smul]
  · intro B b
    rw [eq _ _ (v _ b),sub_self,mul_zero,zero_smul]
  · intro i l B b
    obtain ⟨y,h⟩ := p _ _ _ b
    exact ⟨_,eq _ _ h⟩

end SymbolLoss

end QINilpotent.PaperII
