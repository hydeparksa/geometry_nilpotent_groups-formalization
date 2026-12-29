module

public import QINilpotent.PaperI.FibreDegree.Bound

/-! Factoring through a graded projection preserves Lipschitz continuity on horizontal lines. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Filter Topology
open scoped NNReal ContDiff Pointwise

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    {D : Dilations G} {K J : ℝ≥0}
variable {L V : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {c : ℕ} (H : Stratified e D i c)
variable {N M : Type*} [Group N] [MetricSpace N] [IsTopologicalGroup N]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    {d : ExpChart N M} {j : V →ₗ[ℝ] M} {D' : Dilations N} {m : ℕ}
    (T : Stratified d D' j m)
variable {π : G →* N} (h : Flow.Graded d j e i π LinearMap.id)
variable {F : G → N} (hf : LipschitzWith K F)
    (one : F 1 = 1) (left : ∀ a, π a = 1 → ∀ x, F (a*x) = F a * F x)
    [FiniteDimensional ℝ L] [FiniteDimensional ℝ M]
    [FiniteDimensional ℝ V]
    [IsIsometricSMul G G] [IsIsometricSMul N N]

include H T h hf left
omit [IsIsometricSMul N N] [FiniteDimensional ℝ V] in
theorem factor (kill : ∀ a, π a = 1 → F a = 1) :
    ∃ U : N → N, (∀ x, U (π x) = F x) ∧ Along T.horizontal U := by
  choose s hs using graded_onto T h Function.surjective_id
  let U := F ∘ s
  have he (x : G) : U (π x) = F x := by
    have hc : π (s (π x) * x⁻¹) = 1 := by rw [map_mul,map_inv,hs,mul_inv_cancel]
    have hh := left _ hc x
    rw [inv_mul_cancel_right,kill _ hc,one_mul] at hh
    exact hh
  refine ⟨U,he,fun y v => ?_⟩
  have eq : U ∘ path T.horizontal y v = F ∘ path H.horizontal (s y) v := by
    funext t
    rw [Function.comp_apply,Function.comp_apply,← he]
    change U (y * d.exp (j (t • v))) = U (π (s y * e.exp (i (t • v))))
    rw [map_mul,hs,h.lift,LinearMap.id_apply]
  rw [eq]
  exact along_lip H.horizontal hf _ _

end QINilpotent.PaperI.Geometry
