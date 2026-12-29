module

public import QINilpotent.PaperI.PowerMark.Range

/-! The reference homomorphism has the prescribed intrinsic first component on every word. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure

universe u
variable {Ω L : Type u} {G H M : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {θ : L →ₗ[ℝ] Values M (Hilbert μ)}
variable {A : Type*} [Group A] [MetricSpace A] {F : Cocycle μ G d}
    {N : Submodule ℝ M}
variable [IsTopologicalGroup H] {m : ℕ} {D : CentralFiltration d m} (Q : Split D)
    [IsProbabilityMeasure μ] [IsTopologicalGroup G] [FiniteDimensional ℝ L]
    {c : ℕ} (C : CentralFiltration e c) (h : F.Marked e S θ)

variable [IsTopologicalGroup A] {W P ι : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [Fintype ι]
    {a : ExpChart A W} {i : P →ₗ[ℝ] W} {δ : Dilations A} {k : ℕ}
    (J : Stratified a δ i k) (v : Basis ι ℝ P) {U : Type*} [AddCommGroup U] [Module ℝ U]
    {r : A →* G} {s : A →* H} {X : ι → L} {Y : ι → M}
    (phys : ∀ j, ∀ t : ℝ, r (a.exp (t • i (v j))) = e.exp (t • X j))
    (mark : ∀ j, ∀ t : ℝ, s (a.exp (t • i (v j))) = d.exp (t • Y j))

include J phys mark C D in
theorem reference :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (second I) U) (B : L →ₗ[ℝ] M)
      (_b : FirstMap e B I) (_hx : ∀ j, X j ∈ FirstMap.inner B I) (_hy : ∀ j, Y j ∈ I),
    (∀ j, V.p (Y j) = V.p (B (X j))) →
    ∀ g, V.p (d.exp.symm (s g)) = V.p (B (e.exp.symm (r g))) := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  intro _ _ I V B b hx hy agree g
  have hm := hom_in J v phys (b.exp_mem C) hx
  have hN : d.ideal I.toSubmodule := fun _ _ ht => I.lie_mem ht
  have hin (x : A) : d.exp.symm (s x) ∈ I.toSubmodule :=
    hom_in J v mark (D.exp_mem hN.closedUnder) hy x
  have layer := pairing_layers D I V 0 (fun _ _ => rfl) 0
  refine travel_induction J v (P := fun x => V.p (d.exp.symm (s x)) =
    V.p (B (e.exp.symm (r x)))) ?_ ?_ g
  · simp [← d.zero,← e.zero]
  intro x h j t
  let z := a.exp (t • i (v j))
  have hs := layer.first D (hin x) (hin z)
  simp only [ExpChart.product,d.exp.apply_symm_apply] at hs
  rw [map_mul s,map_mul r,hs,b.mul V C (hm x) (hm z),h]
  simp only [z,phys,mark,e.exp.symm_apply_apply,d.exp.symm_apply_apply,map_smul,agree]

end QINilpotent.PaperI.Powers
