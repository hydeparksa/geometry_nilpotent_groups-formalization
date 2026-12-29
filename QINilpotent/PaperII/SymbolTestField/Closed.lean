module

public import QINilpotent.PaperII.SymbolTestField.Change

/-! A genuine family for filtered elimination. Exact changes are made on
smooth approximants and d² is used there. -/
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
open MeasureTheory Measure NNReal FiniteType
variable [MeasurableSpace G] [BorelSpace G] (vol : Measure G) [IsHaarMeasure vol]
    {θ : G → Form L n} {σ : fullGroup H.horizontal}

namespace Approx

variable (b : Limit) (u v : Approx H n)

noncomputable def sub : Approx H n where
  form σ t := u.form σ t - v.form σ t
  sm σ t := ContDiff.sub (u.sm σ t) (v.sm σ t)

def IsClosed (u : Approx H n) : Prop := ∀ σ t, exterior e (u.form σ t) = 0

omit [MeasurableSpace G] [BorelSpace G] [FiniteDimensional ℝ V] in
theorem sub_exact {k : ℕ} (u : Approx H (k+1)) (h : u.IsClosed) (v : Approx H k) :
    (u.sub v.der).IsClosed := by
  intro σ t
  rw [sub,exterior_sub H (u.sm σ t) (v.der.sm σ t),h σ t]
  change 0 - exterior e (exterior e (v.form σ t)) = 0
  rw [square_zero H (v.sm σ t),sub_zero]

theorem read_sub : (u.sub v).read vol b = u.read vol b - v.read vol b := by
  apply LinearMap.ext
  intro C
  funext σ
  apply LinearMap.ext
  intro φ
  rw [read_apply,LinearMap.sub_apply,Pi.sub_apply,LinearMap.sub_apply,read_apply,read_apply,
    ← map_sub]
  congr 1
  funext t
  simp only [values,LinearMap.comp_apply,Pi.sub_apply]
  have z : coefficientMap ((u.sub v).sm σ t) (pushChain (lift σ) _ C) =
      coefficientMap (u.sm σ t) (pushChain (lift σ) _ C) -
      coefficientMap (v.sm σ t) (pushChain (lift σ) _ C) := by
    apply ContinuousMap.ext
    intro x
    exact map_sub (pushChain (lift σ) _ C) (u.form σ t x) (v.form σ t x)
  rw [observe,observe,observe,LinearMap.comp_apply,LinearMap.comp_apply,
    LinearMap.comp_apply,z,map_sub,LinearMap.sub_apply]

theorem closed (f : Frame H Y μ) (h : u.IsClosed) : ClosedField f (act H) (u.read vol b) := by
  intro C
  rw [← read_der]
  funext σ
  apply LinearMap.ext
  intro φ
  rw [read_apply]
  have z (t : ℝ) : u.der.values vol σ t C φ = 0 := by
    rw [values,LinearMap.comp_apply,observe_apply]
    simp [der,h σ t]
  rw [show (fun t => u.der.values vol σ t C φ) = 0 from funext z,map_zero]
  rfl

noncomputable def family (f : Frame H Y μ) (n : ℕ) : Family f (act H) n where
  fields := {Θ | ∃ u : Approx H (n+1), u.IsClosed ∧ u.read vol b = Θ}
  closed := by
    rintro _ ⟨u,h,rfl⟩
    exact u.closed vol b f h
  exact_change := by
    rintro _ ⟨u,h,rfl⟩ J
    let v := u.primitive J
    refine ⟨_,⟨_,u.sub_exact h v,rfl⟩,fun C => ?_⟩
    rw [read_sub,LinearMap.sub_apply,read_der vol b v f]
    simp only [v,read_primitive,LinearMap.comp_apply]

end Approx

end SymbolTest

end QINilpotent.PaperII
