module

public import QINilpotent.PaperI.StationaryVelocity.Endpoint

/-! The honest layer spaces for a choice of splitting. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {c : ℕ}
    {C : CentralFiltration e c} (P : Split C)
namespace Split

noncomputable abbrev Layer (i : ℕ) := LinearMap.range (P.pr i)

noncomputable def project (i : ℕ) : L →ₗ[ℝ] P.Layer i := (P.pr i).rangeRestrict

theorem project_val (i : ℕ) (x : L) : (P.project i x).val = P.pr i x := rfl

theorem project_surj (i : ℕ) : Function.Surjective (P.project i) :=
  fun x => by
    obtain ⟨y,hy⟩ := x.property
    exact ⟨y,Subtype.ext hy⟩

theorem fix_layer (i : ℕ) (x : P.Layer i) : P.pr i x.val = x.val := by
  obtain ⟨y,hy⟩ := x.property
  rw [← hy,P.pr_pr]

theorem layer_mem (i : ℕ) (x : P.Layer i) : x.val ∈ series C i := by
  rw [← P.fix_layer i x]
  exact P.pr_mem _ _

theorem project_zero {i : ℕ} (x : L) : P.project i x = 0 ↔ P.pr i x = 0 :=
  ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩

theorem first_ker (x : L) : P.project 0 x = 0 ↔ x ∈ series C 1 := by
  rw [project_zero,P.mem_iff]
  exact ⟨fun h i hi => by
    have e : i = 0 := by omega
    rwa [e],fun h => h 0 (by decide)⟩

end Split

end QINilpotent.PaperI.Scaling
