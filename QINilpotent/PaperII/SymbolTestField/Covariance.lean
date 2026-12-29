module

public import QINilpotent.PaperII.SymbolTestField.Limit

/-! Transporting a solution in the source index and on the chain variables. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolTest
open Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β δ κ : T →ₗ[ℝ] ℝ}
    {n j k r q : ℕ} {u v : V} {x y : L} {C : Chain L n} {B : Chain L (n+1)}
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L}

noncomputable def translate (σ : fullGroup H.horizontal) : End ℂ (Bundle H) where
  toFun f a := f (a*σ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem translate_derivative (σ : fullGroup H.horizontal) (v : V) (x : Bundle H) :
    translate σ (act H (i v) x) = act H (i (σ.val v)) (translate σ x) := by
  funext a
  change act H (i v) x (a*σ) = act H (i (σ.val v)) (translate σ x) a
  rw [act_apply,act_apply,lift_mul]
  change weakField (stratifiedLaw H) univ (lift a (lift σ (i v))) (x (a*σ)) = _
  have h : lift σ (i v) = i (σ.val v) := (lifts (realised σ)).first v
  rw [h]
  rfl

omit [FiniteDimensional ℝ V] in
theorem cut_natural (m : Realises H a A) (C : Chain L n) (q : ℕ) :
    cut H _ q (pushChain A _ C) = pushChain A _ (cut H _ q C) := by
  let f : End ℝ (Form L n) := (ContinuousAlternatingMap.compContinuousLinearMapCLM A).toLinearMap
  apply ContinuousLinearMap.ext
  intro b
  exact congrArg C (project_natural H f (fun _ _ h => weight_pull m h) q b).symm

def Covariant (H : Stratified e D i c) (u : Chain L n →ₗ[ℝ] Bundle H) :=
  ∀ (σ : fullGroup H.horizontal) C, translate σ (u C) = u (pushChain (lift σ) _ C)

theorem Covariant.columns {u : Chain L (n+1) →ₗ[ℝ] Bundle H}
    (h : Covariant H u) (P : Gauge H n) (q : ℕ) : Covariant H (columns P q u) := by
  intro σ C
  simp only [SymbolTest.columns,LinearMap.comp_apply,h σ,cut_natural (realised σ),P.comm (realised σ)]

theorem Covariant.character {u : Chain L n →ₗ[ℝ] Bundle H}
    (h : Covariant H u) {ξ : V →ₗ[ℝ] ℂ} {w : Chain L n →ₗ[ℝ] ℂ}
    (d : Character ((act H).comp i) u ξ w) {A : V →L[ℝ] V}
    (a : A ∈ operators (fullGroup H.horizontal)) :
    Character ((act H).comp i) u (ξ.comp A.toLinearMap)
      (w.comp (pushChain (extend H A) n)) := by
  obtain ⟨σ,m,rfl⟩ := a
  exact d.transport _ _ (translate (H := H) ⟨σ,m⟩)
    (translate_derivative _) (h _)

end SymbolTest

end QINilpotent.PaperII
