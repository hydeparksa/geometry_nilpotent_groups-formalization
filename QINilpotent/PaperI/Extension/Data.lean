module

public import QINilpotent.PaperI.FibreDegree.Theorem
public import QINilpotent.PaperII.Carnot.Quotient

/-! The extension is the quotient retaining the ordinary cone and the prescribed cubic readings. -/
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

structure Extension (_H : Stratified e D i c) (_T : Stratified d D' j m) (Z : Type*)
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] where
  π : G →* N
  graded : Flow.Graded d j e i π LinearMap.id
  third : L →ₗ[ℝ] Z
  ordinary : ∀ x ∈ stratum e i 2, third x = 0 → π (e.exp x) = 1

namespace Extension
variable {H T} (Q : Extension H T Z)

noncomputable def space : Submodule ℝ L where
  carrier := {x | e.logHom d Q.π Q.graded.cont x = 0 ∧
    (∀ v, Q.third (H.second x v) = 0) ∧ Q.third (H.layer 2 x) = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨hx,hv,hz⟩ ⟨hy,hw,ht⟩
    exact ⟨by rw [map_add,hx,hy,zero_add],fun v => by
      rw [map_add,add_apply,map_add,hv,hw,zero_add],by
      rw [map_add,map_add,hz,ht,zero_add]⟩
  smul_mem' := by
    rintro r x ⟨hx,hv,hz⟩
    exact ⟨by rw [map_smul,hx,smul_zero],fun v => by
      rw [map_smul,smul_apply,map_smul,hv,smul_zero],by
      rw [map_smul,map_smul,hz,smul_zero]⟩

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ M] in
theorem mem (x : L) : x ∈ Q.space ↔ Q.π (e.exp x) = 1 ∧
    (∀ v, Q.third (H.second x v) = 0) ∧ Q.third (H.layer 2 x) = 0 :=
  and_congr_left' (match_ker e d Q.graded.cont x).symm

theorem zero_first {x : L} (hx : x ∈ Q.space) : H.first x = 0 := by
  rw [← H.horizontal_exp]
  exact (Q.graded.horizontal T H _).symm.trans (by rw [((Q.mem x).mp hx).1,T.horizontal.one])

end Extension

end QINilpotent.PaperI.Geometry
