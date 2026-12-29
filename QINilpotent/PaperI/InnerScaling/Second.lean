module

public import QINilpotent.PaperI.VelocityRestriction.Inheritance

/-! The second term of the intrinsic series in subspace coordinates. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    {m : ℕ} (D : CentralFiltration d m)
    {N : Submodule ℝ M} {K : Subgroup H} (mK : d.matches K N)

noncomputable def derived (d : ExpChart H M) (N : Submodule ℝ M) :=
  Submodule.span ℝ {z | ∃ x ∈ N, ∃ y ∈ N, d.ad x y = z}

omit [FiniteDimensional ℝ M] in
theorem derived_eq :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ I : LieIdeal ℝ M, derived d I.toSubmodule = (second I).toSubmodule := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  intro _ _ I
  rw [second,LieSubmodule.lieIdeal_oper_eq_linear_span']
  rfl

theorem restrict_second (x : N) : x ∈ series (restrict D mK) 1 ↔ x.val ∈ derived d N := by
  rw [series_succ]
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨u,v,_,rfl⟩ := ha
      rw [mK.restrict_ad]
      exact Submodule.subset_span ⟨_,u.property,_,v.property,rfl⟩
    | zero => exact Submodule.zero_mem _
    | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
    | smul a b _ hb => exact Submodule.smul_mem _ a hb
  · intro h
    let T := series (restrict D mK) 1
    have le : derived d N ≤ T.map N.subtype := by
      apply Submodule.span_le.mpr
      rintro _ ⟨u,hu,v,hv,rfl⟩
      exact ⟨(mK.restrict D.smooth).ad ⟨u,hu⟩ ⟨v,hv⟩,
        (intrinsic (restrict D mK)).lower _ (p := 0) Submodule.mem_top,
        mK.restrict_ad D.smooth _ _⟩
    obtain ⟨y,hy,he⟩ := le h
    have hh : y = x := Subtype.ext he
    rw [← series_succ,← hh]
    exact hy

end QINilpotent.PaperI.Scaling
