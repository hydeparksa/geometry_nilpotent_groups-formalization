module

public import QINilpotent.PaperI.VariationDescent.Functions

/-! In the frame determined by the invertible block, the two descended equations are the horizontal system of the leading tensor. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry.Variation
open Module Set
open PaperII Filter Topology Metric
open scoped NNReal ContDiff Pointwise

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]

variable {U : Substitution H}
variable {Z ι : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {τ : Triple V Z} (f : Flag.Frame τ ι) (q : L →ₗ[ℝ] Z)
    {r t : ℕ → ℝ} {l : Ultrafilter ℕ}
variable {B : V →ₗ[ℝ] V} {u : G → V}
namespace Motion
variable [IsIsometricSMul G G] {m : Motion U l B u} {w w' : List V}
variable {f q} {p : L →ₗ[ℝ] Z}
    {Y : List V → V →L[ℝ] L} {W : List V → L} (h : m.Reads Y W)
    (hl : (l : Filter ℕ) ≤ atTop) (hp : Limit U f q r t p) (test : Tests U f q l r t m.ε m.F)
include h hl hp test
variable {D₀ : V ≃ₗ[ℝ] V} (idB : ∀ v, B v = clean f (D₀ v))
include idB

omit h hl hp test idB [IsIsometricSMul G G] in
theorem frame_word (H : Stratified e D i c) (D₀ : V ≃ₗ[ℝ] V) (w : List V) (v : V) (s : ℝ) :
    wordPoint H w * (targetFrame H.horizontal D₀).lift (s • v) =
      wordPoint H ((s • D₀.symm v) :: w) := by
  rw [target_lift,map_smul,wordPoint]

theorem Reads.system : ∃ (y : G → V →ₗ[ℝ] Z) (z : G → Z),
    HorizontalSystem (targetFrame H.horizontal D₀) f.leading u y z := by
  obtain ⟨y,z,hy⟩ := h.descend hl hp test
  have he (v : V) : B (D₀.symm v) = clean f v := by rw [idB,D₀.apply_symm_apply]
  refine ⟨y,z,?_,?_⟩
  · intro a v x s
    obtain ⟨w,rfl⟩ := words_onto H x
    simp only [frame_word,fun w => (hy w).1]
    let E := p.toContinuousLinearMap.comp (ContinuousLinearMap.apply ℝ L (clean f a))
    have g := E.hasFDerivAt.comp_hasDerivAt s (h.deriv w (D₀.symm v) s).1
    change HasDerivAt (fun t : ℝ => p (Y ((t • D₀.symm v) :: w) (clean f a)))
      (p ((-cross H.tensor (B (D₀.symm v)) (val H u w (D₀.symm v) s)) (clean f a))) s at g
    rw [neg_apply,map_neg,cross_eval,hp.leading,he] at g
    have hs (a : V) : a - a ∈ f.leading.common := by simp
    rw [f.leading.congr_mod_common (clean_leading f a) (clean_leading f v)
      (hs _)]
    exact g
  · intro v x s
    obtain ⟨w,rfl⟩ := words_onto H x
    simp only [frame_word,fun w => (hy w).1,fun w => (hy w).2]
    have g := p.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s (h.deriv w (D₀.symm v) s).2
    change HasDerivAt (fun t : ℝ => p (W ((t • D₀.symm v) :: w)))
      (p (-Y ((s • D₀.symm v) :: w) (B (D₀.symm v)))) s at g
    rwa [map_neg,he] at g

end Motion

end QINilpotent.PaperI.Geometry.Variation
