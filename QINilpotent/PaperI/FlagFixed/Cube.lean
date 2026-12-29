module

public import QINilpotent.PaperI.FlagFixed.Uniform

/-! Brouwer on the selected jump coordinates. The map on the whole coordinate space is bounded and Lipschitz. -/
@[expose] public section
namespace QINilpotent.PaperI.Flag
open Module Set
open Filter Topology Metric MeasureTheory Measure PaperII.Degree
open scoped ContDiff

variable {V Z : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup Z] [Module ℝ Z]
namespace Trial
variable (t : Triple V Z) {θ : ℝ} (s : Finset (Submodule ℝ V))

noncomputable def update (θ : ℝ) (u : s → ℝ) (S : s) : ℝ :=
  ((ofCube s u).response t θ).jump S.val

theorem update_cont (h : 0 < θ) : Continuous (update t s θ) := by
  let K : NNReal := ⟨4 * θ * Fintype.card s,by positivity⟩
  apply LipschitzWith.continuous (K := K)
  apply LipschitzWith.of_dist_le_mul
  intro u v
  apply (dist_pi_le_iff (by positivity)).mpr
  intro S
  rw [Real.dist_eq]
  have n : 0 ≤ (Fintype.card s : ℝ) * dist u v := by positivity
  apply (Height.jump_bound S.val (by positivity) (response_bound t h n
    (cube_distance s u v))).trans
  change _ ≤ 4 * θ * Fintype.card s * dist u v
  exact le_of_eq (by ring)

theorem update_bound (θ : ℝ) (u : s → ℝ) : ‖update t s θ u‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro S
  have a : update t s θ u S ∈ Icc (0 : ℝ) 1 :=
    ((ofCube s u).response t θ).jump_mem _
  rw [Real.norm_eq_abs,abs_of_nonneg a.1]
  exact a.2

theorem fixed (h : 0 < θ) :
    ∃ u : s → ℝ, (ofCube s u).a = ((ofCube s u).response t θ).total s := by
  obtain ⟨u,e⟩ := fixed_point (update_cont t s h) (update_bound t s θ)
  have a : (ofCube s (update t s θ u)).a = ((ofCube s u).response t θ).total s :=
    jump_sum _ _ ((ofCube s u).nonneg t θ)
  exact ⟨u,by rw [← a,e]⟩

end Trial

end QINilpotent.PaperI.Flag
