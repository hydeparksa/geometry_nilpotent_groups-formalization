module

public import QINilpotent.PaperII.Entire.Vector
public import QINilpotent.PaperII.Graph.Fubini

/-! On almost every translate of a commuting plane the
horizontal restriction has the prescribed differential. Its
bilipschitz bound follows by projecting back to the plane. -/
@[expose] public section
namespace QINilpotent.PaperII.EntirePlane
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible ChartPolynomial
open QINilpotent.PaperII.Fibres Graph PlaneCR Complex
open scoped RealInnerProductSpace InnerProduct
open Plane
open Phase

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}
    [FiniteDimensional ℝ L]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [FiniteDimensional ℝ V]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [SecondCountableTopology G] {B : G ≃ G} {k l : ℝ≥0}
    {J : V →L[ℝ] V} {T : ℂ →L[ℝ] V} {x y : G} {u : G → V}
    {v : V} {S : Set V}

def Rotates (H : Stratified e D i c) (μ : Measure G) (B : G ≃ G)
    (T : ℂ →L[ℝ] V) (J : V →L[ℝ] V) : Prop :=
  ∀ᵐ x ∂μ, ∃ A : V →ₗ[ℝ] V, blockAt H.horizontal B x A ∧ A (T 1) ≠ 0 ∧
    (A (T I) = J (A (T 1)) ∨ A (T I) = -J (A (T 1)))

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] in
theorem inverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : E →L[ℝ] V}
    (H : Stratified e D i c) (d : LipschitzWith l B.symm)
    (r : Function.Injective T) (x : G) :
    ∃ C : ℝ≥0, AntilipschitzWith C (B ∘ sheet e i T x) := by
  obtain ⟨A,h⟩ := T.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr r)
  obtain ⟨_,u⟩ := H.horizontal.proj_lip
  let v := A.toContinuousLinearMap
  have b := v.lipschitzWith.comp ((u.comp d).sub (LipschitzWith.const (H.horizontal.p x)))
  have p (s : E) : v (H.horizontal.p (B.symm (B (sheet e i T x s))) - H.horizontal.p x) = s := by
    rw [Equiv.symm_apply_apply,sheet,H.horizontal.add,show H.horizontal.p (e.exp (i (T s))) =
      T s from H.horizontal.proj _,add_sub_cancel_left]
    exact LinearMap.congr_fun h s
  have w (y z : E) := b.dist_le_mul (B (sheet e i T x y)) (B (sheet e i T x z))
  simp only [Function.comp_apply,p] at w
  exact ⟨_,AntilipschitzWith.of_le_mul_dist w⟩

theorem Rotates.sheets (h : Rotates H μ B T J) (p : Flat e i T) (a : LipschitzWith k B) :
    ∀ᵐ x ∂μ, Alternatives J (H.horizontal.p ∘ B ∘ sheet e i T x) := by
  filter_upwards [sheet_ae (e := e) (i := i) (T := T) (ν := volume) h] with x t
  obtain ⟨_,u⟩ := H.horizontal.proj_lip
  obtain ⟨_,l⟩ := p.lip H x
  filter_upwards [t,(u.comp (a.comp l)).ae_differentiableAt] with z d r
  obtain ⟨A,b,v,w⟩ := d
  have c (y) : fderiv ℝ (H.horizontal.p ∘ B ∘ sheet e i T x) z y = A (T y) :=
    p.block (J := ContinuousLinearMap.id ℝ V) a b r y
  rw [c,c]
  exact ⟨v,w⟩

end QINilpotent.PaperII.EntirePlane
