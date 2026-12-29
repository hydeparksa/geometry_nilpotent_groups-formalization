module

public import QINilpotent.PaperI.ScaleSmall.Segment

/-! Lift a finite family of velocities to any of its moment spaces. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ContDiff Pointwise

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {G : Type*} [Group G] {S : Action G (Hilbert μ)}
variable [IsProbabilityMeasure μ] [TopologicalSpace G] [IsTopologicalGroup G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {α : L →ₗ[ℝ] Hilbert μ} (T : Spatial S) (strong : S.Strong) (ha : ∀ a, All (α a))

variable {p : ENNReal}
section
omit [IsProbabilityMeasure μ]

noncomputable def lift [Fact (1 ≤ p)] (ht : p ≠ ⊤) : L →ₗ[ℝ] Lp ℝ p μ where
  toFun x := (ha x p ht).toLp _
  map_add' x y := by
    apply Lp.ext
    apply (ha _ p ht).coeFn_toLp.trans
    rw [← MemLp.toLp_add]
    apply EventuallyEq.trans _ (MemLp.coeFn_toLp _).symm
    rw [map_add]
    exact Lp.coeFn_add _ _
  map_smul' t x := by
    apply Lp.ext
    apply (ha _ p ht).coeFn_toLp.trans
    rw [RingHom.id_apply,← MemLp.toLp_const_smul]
    apply EventuallyEq.trans _ (MemLp.coeFn_toLp _).symm
    rw [map_smul]
    exact Lp.coeFn_smul _ _

theorem lift_norm [Fact (1 ≤ p)] (ht : p ≠ ⊤) (x : L) : ‖lift ha ht x‖ = size p (α x) :=
  Lp.norm_toLp _ (ha x _ ht)

end

theorem fourth (x : L) : embed (lift ha (p := 4) (by norm_num) x) = α x := by
  apply Lp.ext
  exact (embed_ae _).trans (ha x 4 (by norm_num)).coeFn_toLp

include T strong ha in
omit [IsTopologicalGroup G] [IsProbabilityMeasure μ] in
theorem compact_bound [FiniteDimensional ℝ L] {B : Set G} (hB : IsCompact B)
    (p : ENNReal) (hp : 2 ≤ p) (ht : p ≠ ⊤) :
    ∃ M : ℝ, ∀ g ∈ B, size p (Scalar.integral e S α g) ≤ M := by
  have hp' : 1 ≤ p := le_trans (by norm_num) hp
  have : Fact (1 ≤ p) := ⟨hp'⟩
  obtain ⟨M,hM⟩ := hB.exists_bound_of_continuousOn
    ((lift ha ht).continuous_of_finiteDimensional.comp e.exp.symm.continuous).continuousOn
  refine ⟨M,fun g hg => ?_⟩
  apply (integral_bound T strong ha _ hp' ht).trans
  rw [← lift_norm ha ht]
  exact hM g hg

end QINilpotent.PaperI.Scaling
