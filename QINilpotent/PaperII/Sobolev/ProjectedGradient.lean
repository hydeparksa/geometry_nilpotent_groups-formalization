module

public import QINilpotent.PaperII.Sobolev.WeakGradient

/-! Paper II §2, red:gradient. The coordinates on the target and
the horizontal basis specify the Euclidean metrics. The matrix space
carries the Hilbert–Schmidt norm. Both estimates use the same constant. -/
@[expose] public section
namespace QINilpotent.PaperII
open Module MeasureTheory Measure Weak Filter Topology Set Metric
open scoped RealInnerProductSpace ContDiff

namespace Sobolev
open OrthogonalAction
open Projected
open scoped InnerProductSpace

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
    (B : Submodule ℝ (EuclideanSpace ℝ (κ × ι)))
variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    [FiniteDimensional ℝ L]
    (v : Basis ι ℝ V) [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]

noncomputable def horizontalMatrix (e : ExpChart G L) (i : V →ₗ[ℝ] L)
    (v : Basis ι ℝ V) (u : κ → G → ℝ) (g : G) : EuclideanSpace ℝ (κ × ι) :=
  WithLp.toLp 2 (fun p : κ × ι => field e (i (v p.2)) (u p.1) g)

omit [Fintype κ] [Fintype ι] in
include H in
theorem smooth_gradient (u : κ → G → ℝ) (sm : ∀ a, smooth e (u a))
    (cp : ∀ a, HasCompactSupport (u a)) :
    HasGradient (e := e) (i := i) v μ u (horizontalMatrix e i v u) := by
  let : MeasurableSpace L := borel L
  have : BorelSpace L := ⟨rfl⟩
  have := haar_right e D μ H.smooth
  let law := stratifiedLaw H
  refine ⟨fun a => (sm a).continuous.memLp_of_hasCompactSupport (cp a),?_,?_⟩
  · intro p
    have supp := field_support law (sm p.1) (i (v p.2))
    exact ((sm p.1).field law _).continuous.memLp_of_hasCompactSupport
      ((cp p.1).of_isClosed_subset (isClosed_tsupport _) supp)
  · intro p φ
    let f : C(G,ℝ) := ⟨u p.1,(sm p.1).continuous⟩
    let g : C(G,ℝ) := ⟨field e (i (v p.2)) (u p.1),((sm p.1).field law _).continuous⟩
    have eq := regular_derivative μ law (i (v p.2)) (f := f) (g := g)
      (fun x => field_line law (sm p.1) x _)
    have val := DFunLike.congr_fun eq φ
    rw [weakField_apply,regular_apply,regular_apply,← Complex.ofReal_neg] at val
    exact Complex.ofReal_injective val.symm

theorem projected_gradient [MeasurableSpace L] [BorelSpace L] (h : noRankOne B) :
    (∃ m, ∀ Ω : Set G, IsOpen Ω → IsConnected Ω → ∀ u : κ → Functional e Ω,
      Projected.apply (projection B)
        (fun p => horizontal (stratifiedLaw H) Ω i (v p.2) (u p.1)) = 0 →
      ∀ a, ∃ p, Poly m p ∧ Represents (μ.map e.exp.symm) (u a) p) ∧
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ u : κ → G → ℝ, (∀ a, smooth e (u a)) → (∀ a, HasCompactSupport (u a)) →
        let X := horizontalMatrix e i v u
        normTwo μ X ≤ C * normTwo μ (fun g => Bᗮ.starProjection (X g))) ∧
      ∀ (u : κ → G → ℝ) (X : G → EuclideanSpace ℝ (κ × ι)),
        HasGradient (e := e) (i := i) v μ u X →
        normTwo μ X ≤ C * normTwo μ (fun g => Bᗮ.starProjection (X g)) := by
  have := haar_log e D μ H.smooth
  obtain ⟨C,pos,bd⟩ := weak_gradient B H v μ h
  exact ⟨polynomial (projection B) H v ((rankFree_projection B).mpr h) _,
    C,pos,fun u sm cp => bd u _ (smooth_gradient H v μ u sm cp),bd⟩

end Sobolev
end QINilpotent.PaperII
