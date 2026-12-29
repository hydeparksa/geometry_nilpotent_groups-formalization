module

public import QINilpotent.PaperII.SymbolTestHighest.Support

/-! Linear limits of normalised torus translates, including all equations
in the ordered derivatives. -/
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
open NormedSpace
variable {X : V →L[ℝ] V}
variable {f : Frame H Y μ} {w : Chain L n →ₗ[ℝ] ℂ}
    {ξ : V →ₗ[ℝ] ℂ} {U : Chain L n →ₗ[ℝ] Bundle H} {m : ℝ}

noncomputable def zoom (H : Stratified e D i c) (μ : T →ₗ[ℝ] ℝ)
    (w : Chain L n →ₗ[ℝ] ℂ) (Z : T) (m t : ℝ) :=
  Real.exp (t*m) • w.comp (pushChain (toral H μ (t • Z)) n)

def Bound (H : Stratified e D i c) (μ : T →ₗ[ℝ] ℝ)
    (w : Chain L n →ₗ[ℝ] ℂ) (Z : T) (m : ℝ) :=
  ∀ ⦃j δ C⦄, Pure H μ j δ C → w C ≠ 0 → m ≤ δ Z

theorem zoom_pure (Z : T) (m t : ℝ) (h : Pure H μ j δ C) :
    zoom H μ w Z m t C = Real.exp (t*(m-δ Z)) • w C := by
  rw [zoom,LinearMap.smul_apply,LinearMap.comp_apply,h.2,map_smul,smul_smul,← Real.exp_add,
    map_smul,smul_eq_mul,mul_sub,sub_eq_add_neg]

theorem zoom_limit (d : Bound H μ w Z m) (h : Pure H μ j δ C) :
    Tendsto (fun t => zoom H μ w Z m t C) atTop (𝓝 (if m = δ Z then w C else 0)) := by
  simp only [zoom_pure Z m _ h]
  by_cases z : w C = 0
  · simp [z]
  rcases (d h z).eq_or_lt with e|e
  · rw [ite_eq_left e]
    simpa only [e,sub_self,mul_zero,Real.exp_zero,one_smul] using
      (tendsto_const_nhds (f := atTop) (x := w C) : Tendsto (fun _ : ℝ => w C) _ _)
  rw [ite_eq_right e.ne]
  simpa only [Function.comp_def,id_eq,zero_smul] using
    (Real.tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg
      (sub_neg.mpr e))).smul_const (w C)

theorem weight_limit (f : Frame H Y μ) (d : Bound H μ w Z m) :
    ∃ b : Chain L n →ₗ[ℝ] ℂ,
      (∀ B, Tendsto (fun t => zoom H μ w Z m t B) atTop (𝓝 (b B))) ∧
      ∀ ⦃j δ B⦄, Pure H μ j δ B → b B = if m = δ Z then w B else 0 := by
  obtain ⟨Λ,hL⟩ := limit_extension (atTop : Filter ℝ)
  let b := (Λ.restrictScalars ℝ).comp (LinearMap.pi (zoom H μ w Z m))
  have eq {j δ} {B : Chain L n} (p : Pure H μ j δ B) :
      b B = if m = δ Z then w B else 0 := hL _ _ (zoom_limit d p)
  refine ⟨b,fun B => ?_,fun _ _ _ a => eq a⟩
  induction B using pure_induction f with
  | base j δ B a =>
    rw [eq a]
    exact zoom_limit d a
  | zero => simp
  | add A B h k => simpa only [map_add] using h.add k
  | mul r B h => simpa only [map_smul] using h.const_smul r

theorem zoom_character (g : Generated (fullGroup H.horizontal) Y μ)
    (cov : Covariant H U) (s : Character ((act H).comp i) U ξ w)
    (Z : T) (m t : ℝ) : Character ((act H).comp i) U (ξ.comp (normal μ (t • Z)).toLinearMap)
      (zoom H μ w Z m t) := by
  have p := (cov.character s (normal_mem g (t • Z))).scale 1 (Real.exp (t*m))
  rw [one_smul,Complex.coe_smul] at p
  exact p

end SymbolTest

end QINilpotent.PaperII
