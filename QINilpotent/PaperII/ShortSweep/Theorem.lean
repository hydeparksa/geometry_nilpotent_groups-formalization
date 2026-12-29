module

public import QINilpotent.PaperII.ShortSweep.Pieces
public import QINilpotent.PaperII.Admissible.Agreement

/-! Paper II, short:K. The chosen piece has nonzero signed image, the cofactor law, constant readings modulo the common subspace, and the corresponding first derivative constraint. -/
@[expose] public section
namespace QINilpotent.PaperII.ShortDirectional
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Weak Complex Stratified Admissible Fibres Area Short
variable {G L V : Type*}
    [Group G] [MetricSpace G] [IsTopologicalGroup G] [IsIsometricSMul G G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}
    [LocallyCompactSpace G]
    {J K : ℝ≥0} {F : G → G} {C : ℝ}
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [SecondCountableTopology G] [FiniteDimensional ℝ V]
    {s : Set G} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {g : G → E}
    (h : AreaMap H μ F s) (a : LocallyLipschitz g)
    {B : V → Submodule ℝ E} {f : E →L[ℝ] ℝ}

def common (B : V → Submodule ℝ E) : Submodule ℝ E where
  carrier := {x | ∀ v, v ≠ 0 → x ∈ B v}
  zero_mem' := fun _ _ => Submodule.zero_mem _
  add_mem' p q := fun v n => Submodule.add_mem _ (p v n) (q v n)
  smul_mem' r _ p := fun v n => Submodule.smul_mem _ r (p v n)

include a in
theorem tangent (H : Stratified e D i c) (μ : Measure G) [IsHaarMeasure μ]
    (M : Submodule ℝ E) (z : E) :
    ∀ᵐ x ∂μ, g x - z ∈ M → ∀ v, diff e i g x v ∈ M := by
  obtain ⟨W,t⟩ := M.exists_isCompl
  let P := (W.projection M t.symm).toContinuousLinearMap
  have eq (u : E) : P u = 0 ↔ u ∈ M := Submodule.projection_apply_eq_zero_iff t.symm
  have b := Admissible.diff_agree H μ (P.lipschitzWith.locallyLipschitz.comp a)
    (LipschitzWith.const (P z)).locallyLipschitz
  filter_upwards [b,Admissible.chain H μ a P.differentiable] with x h j m v
  have q : P (g x) = P z := sub_eq_zero.mp (by rw [← map_sub];exact (eq _).mpr m)
  have f : diff e i (P ∘ g) x = 0 := (h q).trans (diff_at fun _ => hasDerivAt_const _ _)
  rw [P.fderiv] at j
  exact (eq _).mp (LinearMap.congr_fun (j.symm.trans f) v)

include h a in
theorem selection (w : Law H μ F s) (c : Contributes μ e D F s) (k : LipschitzWith K F)
    (b : ∀ x, ‖g x‖ ≤ C) (y : Irreducible B) (d : condition H μ F s g B) :
    ∃ U ⊆ s, Law H μ F U ∧ Contributes μ e D F U ∧
      (∃ z : E, ∀ x ∈ U, g x - z ∈ common B) ∧
      ∀ᵐ x ∂μ, x ∈ U → ∀ v, diff e i g x v ∈ common B := by
  obtain ⟨T,m,_,q,_⟩ := Submodule.exists_finset_span_eq_linearIndepOn ℝ (allowed B)
  obtain ⟨U,r,j,p,s₀⟩ := finite h a w c k b y d m
  obtain ⟨z,n,_⟩ := representative p j.measurable (ae_of_all _ fun _ => trivial)
  have e₁ (x) (u : x ∈ U) : g x - g z ∈ common B := by
    intro v t
    by_contra f
    obtain ⟨φ,o,l⟩ := Submodule.exists_le_ker_of_notMem f
    have e₂ : φ.toContinuousLinearMap ∈ allowed B := ⟨v,t,fun _ a => l a⟩
    let P := ContinuousLinearMap.apply ℝ ℝ (g x - g z)
    have e₃ : Submodule.span ℝ (allowed B) ≤ P.toLinearMap.ker := by
      rw [← q]
      apply Submodule.span_le.mpr
      intro A g₁
      change A (g x - g z) = 0
      rw [map_sub,s₀ _ u _ n _ g₁,sub_self]
    exact o (e₃ (Submodule.subset_span e₂))
  refine ⟨U,r,j,p,⟨g z,e₁⟩,?_⟩
  filter_upwards [tangent a H μ (common B) (g z)] with x w m using w (e₁ x m)

end QINilpotent.PaperII.ShortDirectional
