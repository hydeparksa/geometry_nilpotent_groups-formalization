module

public import QINilpotent.PaperI.Extension.Data

/-! The simultaneous relations form a homogeneous ideal. -/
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
    [FiniteDimensional ℝ L]
    [FiniteDimensional ℝ V]
variable {N M : Type*} [Group N] [MetricSpace N] [IsTopologicalGroup N]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart N M} {j : V →ₗ[ℝ] M} {D' : Dilations N} {m : ℕ}
    (T : Stratified d D' j m)
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

namespace Extension
variable {H T} (Q : Extension H T Z)

theorem ideal : e.ideal Q.space := by
  intro x y hy
  have h₀ : H.layer 0 y = 0 := by rw [← H.incl_first,Q.zero_first hy,map_zero]
  have h₁ : e.logHom d Q.π Q.graded.cont y = 0 := hy.1
  refine ⟨?_,fun v => ?_,?_⟩
  · rw [ExpChart.logHom_ad H.smooth T.smooth,h₁,map_zero]
  · rw [H.second_eval,H.layer_ad_one,h₀,map_zero,map_zero,map_zero]
  · rw [H.layer_ad_two,h₀,map_zero,add_zero,← H.incl_first]
    exact hy.2.1 (H.first x)

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ M] in
theorem commute {r : ℝ} (hr : 0 < r) (g : G) : Q.π (D.δ r g) = D'.δ r (Q.π g) := by
  let f (x : G) := Q.π (D.δ r x) * (D'.δ r (Q.π x))⁻¹
  have inv (v : V) (x : G) : f (x * H.horizontal.lift v) = f x := by
    change f (x * e.exp (i v)) = _
    simp only [f,map_mul,H.scale hr,Q.graded.lift,LinearMap.id_apply,T.scale hr,mul_inv_rev]
    group
  exact mul_inv_eq_one.mp ((H.generates.constant inv g).trans (by simp [f]))

omit [FiniteDimensional ℝ M] in
theorem stable {r : ℝ} (hr : 0 < r) {x : L} (hx : x ∈ Q.space) :
    D.linear e r x ∈ Q.space := by
  obtain ⟨he,hv,hz⟩ := (Q.mem _).mp hx
  rw [Q.mem,D.linear_exp e hr,Q.commute hr,he,map_one,H.second_scale hr,H.layer_scale _ hr]
  exact ⟨rfl,fun v => by rw [smul_apply,map_smul,hv,smul_zero],by rw [map_smul,hz,smul_zero]⟩

end Extension

end QINilpotent.PaperI.Geometry
