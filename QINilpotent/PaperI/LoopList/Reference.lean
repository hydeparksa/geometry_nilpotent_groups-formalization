module

public import QINilpotent.PaperI.LoopList.Terms

/-! The free-list reference and the physical linear representative agree through degree two. -/
@[expose] public section
namespace QINilpotent.PaperI.Loops
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
variable {G L H M : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L] {e : ExpChart G L}
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    {m : ℕ} (D : CentralFiltration d m) {c : ℕ} (C : CentralFiltration e c)
    {b : L →ₗ[ℝ] M} {U : Type*} [AddCommGroup U] [Module ℝ U]
variable {A : Type*} [Group A] [MetricSpace A] [IsTopologicalGroup A]
    {W P ι : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [Fintype ι]
    {a : ExpChart A W} {i : P →ₗ[ℝ] W} {δ : Dilations A} {k : ℕ}
    (J : Stratified a δ i k) (v : Basis ι ℝ P)
    {r : A →* G} {s : A →* H} {X : ι → L}
    (phys : ∀ j, ∀ t : ℝ, r (a.exp (t • i (v j))) = e.exp (t • X j))
    (hr : Continuous r) (hs : Continuous s)

include C J phys in
theorem second_reference :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (M₀ : SecondMark e I b) (_mark : ∀ j, ∀ t : ℝ, s (a.exp (t • i (v j))) = d.exp (t • M₀.ref (X j))),
      ∀ g, M₀.ref (e.exp.symm (r g)) - d.exp.symm (s g) ∈ third I := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  intro _ _ I M₀ mark g
  refine travel_induction J v (P := fun y =>
    M₀.ref (e.exp.symm (r y)) - d.exp.symm (s y) ∈ third I) ?_ ?_ g
  · have he : e.exp.symm 1 = 0 := by rw [← e.zero,e.exp.symm_apply_apply]
    have hd : d.exp.symm 1 = 0 := by rw [← d.zero,d.exp.symm_apply_apply]
    rw [map_one r,map_one s,he,hd,map_zero,sub_zero]
    exact (third I).zero_mem
  intro y hy j t
  rw [map_mul r,map_mul s,phys,mark]
  have h₀ : M₀.ref (t • X j) - t • M₀.ref (X j) ∈ third I := by
    rw [map_smul,sub_self]; exact (third I).zero_mem
  simpa only [ExpChart.product,e.exp.apply_symm_apply,d.exp.apply_symm_apply] using
    marked_product D C I M₀ _ _ _ _ hy h₀

end QINilpotent.PaperI.Loops
