module

public import QINilpotent.PaperI.HorizontalControl.Fibre

/-! A graded homomorphism is Lipschitz and is onto if its first block is. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Filter Topology
open scoped NNReal ContDiff Pointwise

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G] [IsIsometricSMul G G]
    {D : Dilations G} {K J : ℝ≥0}
variable {L V : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {c : ℕ} (H : Stratified e D i c)
    [FiniteDimensional ℝ L]
    [FiniteDimensional ℝ V]
variable {N M W : Type*} [Group N] [MetricSpace N] [IsTopologicalGroup N] [IsIsometricSMul N N]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {d : ExpChart N M} {j : W →ₗ[ℝ] M} {D' : Dilations N} {m : ℕ}
    (T : Stratified d D' j m)
variable {π : G →* N} {A : V →ₗ[ℝ] W} (h : Flow.Graded d j e i π A)

include h T
omit [IsIsometricSMul G G] [IsIsometricSMul N N] [FiniteDimensional ℝ L]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] [IsTopologicalGroup G] in
theorem graded_onto (ha : Function.Surjective A) : Function.Surjective π := by
  have he : π.range = ⊤ := T.generate_of_contains (by
    intro w
    obtain ⟨v,rfl⟩ := ha w
    exact ⟨_,h.lift v⟩)
  intro x
  change x ∈ π.range
  rw [he]
  exact Subgroup.mem_top _

include H in
theorem graded_lip : ∃ K : ℝ≥0, LipschitzWith K π := by
  have : LocallyCompactSpace G := e.exp.symm.isClosedEmbedding.locallyCompactSpace
  obtain ⟨C,hl⟩ := H.horizontal.proj_lip
  have he : T.horizontal.p ∘ π = A ∘ H.horizontal.p := funext (h.horizontal T H)
  have hp := A.toContinuousLinearMap.lipschitzWith.comp hl
  obtain ⟨B,hB⟩ := full_control H T (‖A.toContinuousLinearMap‖₊ * C)
  refine ⟨B,hB π ?_ (by rw [he]; exact hp)⟩
  intro x v
  obtain ⟨K,hK⟩ := path_lip T.horizontal (π x) (A v)
  have hf : π ∘ path H.horizontal x v = path T.horizontal (π x) (A v) := by
    funext t
    change π (x * e.exp (i (t • v))) = π x * d.exp (j (t • A v))
    rw [map_mul,h.lift,map_smul]
  exact ⟨K,hf.symm ▸ hK⟩

end QINilpotent.PaperI.Geometry
