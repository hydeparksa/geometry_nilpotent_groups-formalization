module

public import QINilpotent.PaperI.AreaPhysical.Theorem
public import QINilpotent.PaperI.ScaleSmall.Inner

/-! The physical hypotheses for the area bound follow from additivity and centring on the inner subgroup. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

open PaperII PaperII.Weak
universe u
variable {Ω L : Type u} {G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {S : Action G (Hilbert μ)}

variable {J : Subgroup G} [J.Normal] {N : Submodule ℝ L} {α : L →ₗ[ℝ] Hilbert μ}

theorem PhysicalRow.of_integral (hs : S.Strong) (hJ : e.matches J N)
    (h : Scaling.Additive (subgroup S J) (fun g => Scalar.integral e S α g.val))
    (hm : ∀ X ∈ N, PolyMoments μ (α X)) (h0 : ∀ X ∈ N, α X ∈ (Space.fixed S J).Wᗮ) :
    PhysicalRow e S J N (Scalar.integral e S α) α := by
  refine ⟨(integral_continuous hs).continuousOn,
    fun g hg k hk => h ⟨g,hg⟩ ⟨k,hk⟩,?_,hm,?_⟩
  · intro X hX g hg
    have hh (t : ℝ) : Scalar.integral e S α (g * e.exp (t • X)) =
        Scalar.integral e S α g + S.T g (Scalar.integral e S α (e.exp (t • X))) :=
      h ⟨g,hg⟩ ⟨_,(hJ _).mpr (N.smul_mem t hX)⟩
    simp_rw [hh]
    exact ((S.T g).hasFDerivAt.comp_hasDerivAt 0 (Scalar.derivative hs X)).const_add _
  intro X hX y hy
  exact (Submodule.mem_orthogonal' _ _).mp (h0 X hX) y hy

end QINilpotent.PaperI.Areas
