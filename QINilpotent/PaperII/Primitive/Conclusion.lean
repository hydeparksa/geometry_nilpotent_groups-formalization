module

public import QINilpotent.PaperII.Primitive.Comparison

/-! A primitive of the parallel product. The frozen-coefficient
estimate is quadratic, so its limit identifies the derivative at
every differentiability point of the second factor. -/
@[expose] public section
namespace QINilpotent.PaperII.Primitive
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible ChartPolynomial
open QINilpotent.PaperII.Fibres Graph PlaneCR Complex
open scoped RealInnerProductSpace InnerProduct
open Plane

variable {p q f g h : ℂ → ℂ} {a b χ : ℂ → ℝ} {x y z u v : ℂ} {s : Set ℂ}
    {A : ℂ → ℂ →L[ℝ] ℂ} {φ : ContDiffBump (0 : ℂ)} {r t : ℝ} {k l : ℝ≥0}

variable {u : Filter ℕ} [u.NeBot] {F : ℕ → ℂ → ℂ}

theorem quadratic (a : LocallyIntegrable (form p q) volume)
    (h : LipschitzOnWith k p (closedBall x 2)) (w : LipschitzWith l g)
    (e : ∀ z ∈ closedBall x 2, q =ᶠ[𝓝 z] g)
    (b : ∀ n z, HasFDerivAt (F n) (Leaf.smoothen volume (form p q) n z) z)
    (i : u ≤ atTop) (v : ∀ z, Tendsto (fun n => F n z) u (𝓝 (f z)))
    (d : ‖y-x‖ ≤ 1) :
    ‖(f y - p x * q y) - (f x - p x * q x)‖ ≤
      k * (‖y-x‖ + ‖y-x‖) * l * ‖y-x‖ := by
  by_cases r : y = x
  · simp [r]
  have z : 0 < ‖y-x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr r)
  have c (z : ℂ) : Tendsto (fun n => F n z - p x * Leaf.smoothen volume g n z) u
      (𝓝 (f z - p x * g z)) :=
    (v z).sub (tendsto_const_nhds.mul ((Leaf.smoothen_limit w.continuous z).mono_left i))
  rw [(e y (by rw [mem_closedBall,dist_eq_norm]; linarith)).eq_of_nhds,
    (e x (by simp)).eq_of_nhds]
  apply le_of_tendsto ((c y).sub (c x)).norm
  filter_upwards [((Leaf.shrink (E := ℂ)).mono_left i).eventually (ge_mem_nhds z)] with n t
  exact difference a h w e d t (b n)

theorem frozen (m : LocallyLipschitz p) (j : LocallyLipschitz q)
    (b : ∀ n z, HasFDerivAt (F n) (Leaf.smoothen volume (form p q) n z) z)
    (i : u ≤ atTop) (v : ∀ z, Tendsto (fun n => F n z) u (𝓝 (f z))) (x : ℂ) :
    HasFDerivAt (fun y => f y - p x * q y) (0 : Fibre) x := by
  have c := isCompact_closedBall x 2
  obtain ⟨k,h⟩ := m.locallyLipschitzOn.exists_lipschitzOnWith_of_compact c
  obtain ⟨g,l,w,e⟩ := extend j c
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε r
  have t : Continuous (fun y : ℂ => k * (‖y-x‖ + ‖y-x‖) * l) := by fun_prop
  filter_upwards [closedBall_mem_nhds x (by norm_num : (0:ℝ) < 1),
    t.continuousAt.eventually (ge_mem_nhds (by simpa using r :
      (fun y : ℂ => k * (‖y-x‖ + ‖y-x‖) * l) x < ε))] with y d t'
  change ‖(f y - p x * q y) - (f x - p x * q x) - 0‖ ≤ ε * ‖y-x‖
  rw [sub_zero]
  exact (quadratic (form_int m j) h w e b i v (by simpa [mem_closedBall,dist_eq_norm] using d)).trans
    (mul_le_mul_of_nonneg_right t' (norm_nonneg _))

theorem primitive (m : LocallyLipschitz p) (j : LocallyLipschitz q) (h : Parallel p q) :
    ∃ f : ℂ → ℂ, LocallyLipschitz f ∧ ∀ᵐ x, fderiv ℝ f x = form p q x := by
  choose F a b using fun n => normalise (form_int m j) (curl m j h) (Leaf.bump ℂ n)
  obtain ⟨f,l,v⟩ := limit (uniform m j b) a (Ultrafilter.of atTop)
  refine ⟨f,l,?_⟩
  filter_upwards [ae_diff j] with x d
  have t := (frozen m j b (Ultrafilter.of_le atTop) v x).add (d.hasFDerivAt.const_smul (p x))
  rw [zero_add] at t
  have u : (fun y => f y - p x * q y) + p x • q = f := by ext; simp
  rw [u] at t
  exact t.fderiv

end QINilpotent.PaperII.Primitive
