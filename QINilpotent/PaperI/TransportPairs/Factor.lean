module

public import QINilpotent.PaperI.TransportShort.Rows
public import QINilpotent.PaperI.PathAlgebra.Coordinates

/-! A bilinear form with prescribed row spaces is a sum of rank-one forms with the same constraints. -/
@[expose] public section
namespace QINilpotent.PaperI.Transport
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Measure Areas

variable {U : Type*} [AddCommGroup U] [Module ℝ U]
    {X Y Z : Submodule ℝ (Dual ℝ U)}
    {C : Submodule ℝ (U →ₗ[ℝ] Dual ℝ U)} {B : U →ₗ[ℝ] Dual ℝ U}

def Pairs (C : Submodule ℝ (U →ₗ[ℝ] Dual ℝ U)) (X Y : Submodule ℝ (Dual ℝ U)) :=
  ∀ l ∈ X, ∀ m ∈ Y, l.smulRight m ∈ C

theorem Pairs.factor [FiniteDimensional ℝ U] (h : Pairs C X Y)
    (left : ∀ y, B.flip y ∈ X) (right : ∀ x, B x ∈ Y) : B ∈ C := by
  let : Module.Free ℝ Y := Module.Free.of_divisionRing ℝ Y
  let b := finBasis ℝ Y
  let F := B.codRestrict Y right
  let l := fun j => (b.coord j).comp F
  have hl : ∀ j, l j ∈ X := by
    intro j
    obtain ⟨d,hd⟩ := (b.coord j).exists_extend
    obtain ⟨y,rfl⟩ := (evalEquiv ℝ U).surjective d
    have e : l j = B.flip y := by
      unfold l
      rw [← hd]
      rfl
    rw [e]
    exact left y
  have e : B = ∑ j, (l j).smulRight (b j).1 := by
    apply LinearMap.ext
    intro x
    simp only [LinearMap.sum_apply,LinearMap.smulRight_apply,l,LinearMap.comp_apply,
      Basis.coord_apply]
    have z := congrArg Y.subtype (b.sum_repr (F x)).symm
    rw [_root_.map_sum] at z
    simp only [map_smul] at z
    exact z
  rw [e]
  exact C.sum_mem fun j _ => h _ (hl j) _ (b j).2

theorem Pairs.sup_left (h : Pairs C X Z) (k : Pairs C Y Z) : Pairs C (X ⊔ Y) Z := by
  intro l hl m hm
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hl
  have e : (x+y).smulRight m = x.smulRight m + y.smulRight m := by
    apply LinearMap.ext
    intro u
    simp only [LinearMap.smulRight_apply,LinearMap.add_apply,add_smul]
  rw [e]
  exact C.add_mem (h x hx m hm) (k y hy m hm)

theorem Pairs.sup_right (h : Pairs C Z X) (k : Pairs C Z Y) : Pairs C Z (X ⊔ Y) := by
  intro l hl m hm
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hm
  have e : l.smulRight (x+y) = l.smulRight x + l.smulRight y := by
    apply LinearMap.ext
    intro u
    simp only [LinearMap.smulRight_apply,LinearMap.add_apply,smul_add]
  rw [e]
  exact C.add_mem (h l hl x hx) (k l hl y hy)

theorem pairs_of_cost {cost : Dual ℝ U → ℝ → Prop} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (l : ∀ x ∈ X, cost x a) (r : ∀ y ∈ Y, cost y b) (small : a+b < 1) :
    Pairs (shortPairs cost) X Y :=
  fun x hx y hy => Submodule.subset_span ⟨x,y,a,b,rfl,ha,hb,l x hx,r y hy,small⟩

end QINilpotent.PaperI.Transport
