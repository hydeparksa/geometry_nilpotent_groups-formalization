module

public import QINilpotent.PaperI.VariationDescent.Above

/-! Remove the projection off the common kernel in the three infinitesimal terms. This recovers exactly the tests used in the flag argument. -/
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

omit h hl hp test idB [IsIsometricSMul G G] [FiniteDimensional ℝ V] in
theorem clean_leading (f : Flag.Frame τ ι) (x : V) :
    x - clean f x ∈ f.leading.common := by rw [f.common_eq]; exact clean_diff f x

theorem Reads.infinitesimal (hq : Realises H τ q) (hb : ∀ n, IsBlock f (m.A n))
    {A : V →ₗ[ℝ] V} (hu : ∀ x, u x = A (H.horizontal.p x)) : AboveTest f D₀ A := by
  intro a b d x y z hx hy hz gt
  obtain ⟨w,hw⟩ := words_onto H (e.exp (H.tensor.T x y z))
  have g := h.above hl hp test hq hb hx hy hz gt hw
  rw [h.pure hu hw,map_add,map_add,hp.leading,hp.leading,hp.leading,idB,idB,idB] at g
  have zero (v : V) : v - v ∈ f.leading.common := by simp
  rw [f.leading.congr_mod_common (zero (A x)) (clean_leading f (D₀ y)) (clean_leading f (D₀ z)),
    f.leading.congr_mod_common (clean_leading f (D₀ x)) (zero (A y)) (clean_leading f (D₀ z)),
    f.leading.congr_mod_common (clean_leading f (D₀ x)) (clean_leading f (D₀ y)) (zero (A z))]
  exact g

end Motion

end QINilpotent.PaperI.Geometry.Variation
