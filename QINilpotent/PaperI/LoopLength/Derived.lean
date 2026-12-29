module

public import QINilpotent.PaperI.AreaPhysical.One
public import QINilpotent.PaperI.FreeModel.Universal

/-! Lifting a direction of the derived algebra to the second stratum. -/
@[expose] public section
namespace QINilpotent.PaperI.Loops
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {n : ℕ} (C : CentralFiltration e n)
    {N : Submodule ℝ L} {J : Subgroup G} (m : e.matches J N)
    {c : ℕ} (F : Geometry.Free.Model N c) (le : n ≤ c)

theorem lift_derived {Y : L} (hY : Y ∈ derived e N) :
    ∃ Z ∈ stratum F.e F.i 1, F.linear C le N.subtype Z = Y := by
  induction hY using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨x,hx,y,hy,rfl⟩ := h
    refine ⟨_,mem_next_stratum (⟨x,hx⟩ : N)
        (mem_first_stratum F.e F.i ⟨y,hy⟩),?_⟩
    rw [F.linear_ad,F.linear_lift,F.linear_lift]
    rfl
  | zero => exact ⟨_,Submodule.zero_mem _,map_zero _⟩
  | add x y _ _ u v =>
    obtain ⟨x',hx',rfl⟩ := u
    obtain ⟨y',hy',rfl⟩ := v
    exact ⟨_,Submodule.add_mem _ hx' hy', map_add _ _ _⟩
  | smul a x _ u =>
    obtain ⟨x',hx',rfl⟩ := u
    exact ⟨_,Submodule.smul_mem _ a hx',map_smul _ a _⟩

theorem physical_letter (x : N) (t : ℝ) :
    F.hom C le N.subtype (F.e.exp (t • F.i x)) = e.exp (t • x.val) := by
  rw [← map_smul,F.hom_generator]
  rfl

include m in
theorem physical_in (x : F.G) : F.hom C le N.subtype x ∈ J :=
  hom_in F.H (finBasis ℝ N) (fun j => physical_letter C F le (finBasis ℝ N j))
    m (fun j => (finBasis ℝ N j).property) x

noncomputable def into : F.G →* J :=
  (F.hom C le N.subtype).codRestrict J (physical_in C m F le)

theorem cont_into : Continuous (into C m F le) :=
  (F.cont C le N.subtype).subtype_mk _

end QINilpotent.PaperI.Loops
