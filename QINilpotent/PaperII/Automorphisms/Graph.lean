module

public import QINilpotent.PaperII.Automorphisms.Exponential

/-! A bracket-preserving linear map respects the group law
because its graph is a subalgebra in the product. This supplies
the automorphisms needed to test positivity near the identity. -/
@[expose] public section
namespace QINilpotent.PaperII.Variation
open Module NNReal MeasureTheory Filter Topology Metric Set Cartan NormedSpace
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    [FiniteDimensional ℝ L]
    {A : L →L[ℝ] L}

def Realises (a : V ≃ₗ[ℝ] V) (A : L →L[ℝ] L) : Prop :=
  ∃ U : G ≃* G, extendsBlock H.horizontal a U ∧ ∀ x, e.exp (A x) = U (e.exp x)

include H in
theorem integrate (h : ∀ x y, A (e.ad x y) = e.ad (A x) (A y)) (x y : L) :
    A (e.product (x,y)) = e.product (A x,A y) := by
  let C := H.central
  have stable : (C.pairChart C).closedUnder A.toLinearMap.graph := by
    rintro ⟨x,u⟩ hu ⟨y,v⟩ hv
    change u = A x at hu
    change v = A y at hv
    rw [C.pair_ad]
    change e.ad u v = A (e.ad x y)
    rw [hu,hv,h]
  exact ((C.pair C).product_mem stable (x := (x,A x)) (y := (y,A y)) rfl rfl :
    e.product (A x,A y) = A (e.product (x,y))).symm

theorem realise_of_inverse {a : V ≃ₗ[ℝ] V} {B : L →L[ℝ] L}
    (inv : ∀ x, B (A x) = x) (inv' : ∀ x, A (B x) = x)
    (br : ∀ x y, A (e.ad x y) = e.ad (A x) (A y))
    (gr : ∀ j x, x ∈ stratum e i j → A x ∈ stratum e i j)
    (first : ∀ v, A (i v) = i (a v)) : Realises H a A := by
  let U : G ≃* G := {
    toFun := fun g => e.exp (A (e.exp.symm g))
    invFun := fun g => e.exp (B (e.exp.symm g))
    left_inv := fun g => by simp only [e.exp.symm_apply_apply,inv,e.exp.apply_symm_apply]
    right_inv := fun g => by simp only [e.exp.symm_apply_apply,inv',e.exp.apply_symm_apply]
    map_mul' := by
      intro g h
      obtain ⟨x,rfl⟩ := e.exp.surjective g
      obtain ⟨y,rfl⟩ := e.exp.surjective h
      simp only [e.exp.symm_apply_apply]
      change e.exp (A (e.product (x,y))) = _
      rw [integrate H br,ExpChart.product,e.exp.apply_symm_apply] }
  have eq (x : L) : U (e.exp x) = e.exp (A x) := by
    change e.exp (A (e.exp.symm (e.exp x))) = _
    rw [e.exp.symm_apply_apply]
  refine ⟨U,⟨⟨e.exp.continuous.comp (A.continuous.comp e.exp.symm.continuous),
    e.exp.continuous.comp (B.continuous.comp e.exp.symm.continuous),?_⟩,?_⟩,fun x => (eq x).symm⟩
  · intro r hr g
    obtain ⟨x,rfl⟩ := e.exp.surjective g
    rw [← D.linear_exp e hr,eq,eq,← D.linear_exp e hr]
    apply congrArg e.exp
    induction x using H.layer_induction with
    | zero => simp
    | add x y a b => rw [map_add,map_add,a,b,map_add,map_add]
    | mem j x hx => rw [H.weight hx hr,H.weight (gr j x hx) hr,map_smul]
  · intro v
    change U (e.exp (i v)) = e.exp (i (a v))
    rw [eq,first]

end QINilpotent.PaperII.Variation
