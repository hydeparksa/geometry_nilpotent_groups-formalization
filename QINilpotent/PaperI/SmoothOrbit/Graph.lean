module

public import QINilpotent.PaperI.SmoothOrbit.Strong

/-! Weak orbit identities automatically give a linear graph in all directions. -/
@[expose] public section
namespace QINilpotent.PaperI.Window
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ContDiff

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {S : Action G (Hilbert μ)} {R : FourthAction S}
    {a : L} {u v : Fourth μ}

variable [FiniteDimensional ℝ L] (hS : S.Strong) (law : smoothLaw e)

noncomputable def graphMap {d : L → Fourth μ} (h : ∀ a, Pairing S e a u (d a)) :
    L →ₗ[ℝ] Fourth μ where
  toFun := d
  map_add' a b := by
    apply embed_injective
    apply Action.separate hS law
    intro y hy
    rw [map_add,inner_add_left,h a _ hy,h b _ hy,h (a+b) _ hy]
    simp only [Action.D,field,map_add,inner_add_right,neg_add]
  map_smul' t a := by
    apply embed_injective
    apply Action.separate hS law
    intro y hy
    simp only [RingHom.id_apply,map_smul,real_inner_smul_left,h a _ hy,h (t • a) _ hy,
      Action.D,field,real_inner_smul_right,mul_neg]

theorem graph {d : L → Fourth μ} (h : ∀ a, Pairing S e a u (d a)) (R : FourthAction S) :
    R.Graph e u (graphMap hS law h) := fun a => (h a).strong hS law R

end QINilpotent.PaperI.Window
