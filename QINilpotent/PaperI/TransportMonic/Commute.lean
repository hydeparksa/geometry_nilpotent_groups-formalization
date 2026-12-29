module

public import QINilpotent.PaperI.TransportMonic.Block

/-! Commutation on the row space in Paper I §12. Applied to a left eigenbasis of a passive reading, the two ordered-product bounds force every other reading to preserve its eigenspaces. -/
@[expose] public section
namespace QINilpotent.PaperI.Transport
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Measure Estimates

open FiniteType ComplexPair Ordered

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ} [IsTopologicalGroup G]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {α κ : Type*} {H : Stratified e δ i c} {v : Basis α ℝ V}
    {I Y : α} {x y : Family e μ}
    [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L]
    {ν : Measure L} [IsAddHaarMeasure ν]
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {K : E →ₗ[ℝ] Family e μ} [Finite α]

variable {A B : Module.End ℝ E} {J : α}

def Intertwines (H : Stratified e δ i c) (v : Basis α ℝ V) (ν : Measure L)
    (K : E →ₗ[ℝ] Family e μ) (Y I : α) (A : Module.End ℝ E) : Prop :=
  ∀ X, High (Square μ) ν (letter H v I (K X) - letter H v Y (K (A X)))

omit [Finite α] [FiniteDimensional ℝ E] in
theorem Intertwines.slope (h : Intertwines H v ν K Y I A)
    {X : E} {a : ℝ} (eig : A X = a • X) :
    K X ∈ slopeSpace H v μ ν I Y a := by
  apply torsion_of_derivative
  have b := h X
  rw [eig,map_smul,map_smul] at b
  rw [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply]
  exact b

theorem Edges.commute [Fintype κ] (h : Edges H v ν K Y) (ex : Excludes H v ν K Y)
    (s : Intertwines H v ν K Y I A) (t : Intertwines H v ν K Y J B)
    (b : Basis κ ℝ E) (r : κ → ℝ) (eig : ∀ l, A (b l) = r l • b l) :
    Commute A B := by
  classical
  apply b.ext
  intro l
  let c := fun j => b.coord j (B (b l))
  let u := fun j => c j • b j
  have sum : ∑ j, u j = B (b l) := b.sum_repr _
  have mem (j : κ) : letter H v Y (K (u j)) ∈ slopeSpace H v μ ν I Y (r j) := by
    apply torsion_derivative
    apply s.slope
    rw [show u j = _ from rfl,map_smul,eig,smul_comm]
  have z : letter H v Y (K (∑ j, u j)) ∈ slopeSpace H v μ ν I Y (r l) := by
    rw [sum,← torsion_congr ν (squareCosts μ) H (t (b l))]
    exact torsion_derivative ν (squareCosts μ) H (s.slope (eig l)) _
  have off (j : κ) (ne : r j ≠ r l) : c j = 0 := by
    have d := congrArg (b.coord j) (h.off_block ex r u ne mem z)
    simpa [u,_root_.map_sum,Basis.coord_apply,Basis.repr_self,Finsupp.single_apply] using d
  rw [mul_apply_eq_comp,mul_apply_eq_comp,eig,map_smul,← sum,_root_.map_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases ne : r j = r l
  · simp only [u,map_smul,eig,ne,smul_comm (c j)]
  simp [u,off j ne]

end QINilpotent.PaperI.Transport
