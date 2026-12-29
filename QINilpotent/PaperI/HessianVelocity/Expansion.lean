module

public import QINilpotent.PaperI.HessianVelocity.Modulo

/-! The scalar expansion before identifying the first and second markings. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry

variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart H M} {m : ℕ} (D : CentralFiltration d m)
    {U : Type*} [AddCommGroup U] [Module ℝ U]

open LieSubmodule

theorem tangent_expansion :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (second I) U) (p : Dual ℝ M),
      (∀ a ∈ fourth I, p a = 0) →
      ∀ K ∈ second I, ∀ s ∈ I, ∀ Y ∈ I, ∀ Z ∈ I,
      let u := V.s (V.p (Z-Y))
      p (tangent d K s Y Z u) = p ⁅K,Y⁆ + p (Z-Y-u) +
        p ⁅s,Z - (1/2 : ℝ) • u⁆ +
        p ⁅s,⁅s,(1/2 : ℝ) • Z - (1/6 : ℝ) • u⁆⁆ := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  intro _ _ I V p kill K hK s hs Y hY Z hZ u
  have hi : d.ideal I.toSubmodule := fun _ _ hz => I.lie_mem hz
  have hj : d.ideal (second I).toSubmodule := fun _ _ hz => (second I).lie_mem hz
  have h4 : ∀ a ∈ I.toSubmodule, ∀ b ∈ I.toSubmodule, ∀ c ∈ I.toSubmodule,
      ∀ z ∈ I.toSubmodule, p (d.ad a (d.ad b (d.ad c z))) = 0 :=
    fun a ha b hb c hc z hz => kill _ (lie_mem_lie ha (lie_mem_lie hb (lie_mem_lie hc hz)))
  have hu : u ∈ I := V.mem _
  have hw := tangent_mem D hi.closedUnder (B := (second I).toSubmodule)
    (fun _ hx _ hy => lie_mem_lie hx hy) hs hZ hu (V.diff _ (I.sub_mem hZ hY))
  have he := psi_second D hj (p := p) (fun _ ha _ hb => kill _ (two_left ha hb)) hK hw
  have a := adjoint_three D hi.closedUnder p h4 hs hZ 1
  rw [one_smul,one_smul,one_pow] at a
  change _ = p (d.ad K Y) + p (Z-Y-u) + p (d.ad s (Z - (1/2 : ℝ) • u)) +
    p (d.ad s (d.ad s ((1/2 : ℝ) • Z - (1/6 : ℝ) • u)))
  rw [tangent,map_add,he,map_sub,map_sub,a,dexp_negative D hi.closedUnder p h4 hs hu]
  simp only [map_sub,map_smul,smul_eq_mul]
  ring

end QINilpotent.PaperI.Powers
