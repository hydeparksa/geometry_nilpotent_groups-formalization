module

public import QINilpotent.PaperII.Rotations.Comparison

/-! Every neutral skew operator acts on each parameter space.
The resulting pair of infinitesimal rotations intertwines the
Clifford action. -/
@[expose] public section
namespace QINilpotent.PaperII.DoubleWall
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open NormedSpace
open Edge
open Rotations

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}
    {J I S : Set (T →ₗ[ℝ] ℝ)} {H : T}
    {P Q : Submodule ℝ (V →L[ℝ] V)}
variable (d : Pair G D α)

noncomputable def onRoot (c : ClosedGroup G) (β : T →ₗ[ℝ] ℝ) :
    skewCentraliser G T →ₗ[ℝ] Module.End ℝ (rootSpace G T (-β)) where
  toFun B := (br B.val).restrict fun X x => by
    have e := root_bracket c B.property.1 x
    rwa [zero_add] at e
  map_add' A B := by
    apply LinearMap.ext
    intro X
    apply Subtype.ext
    change br (A.val + B.val) X.val = br A.val X.val + br B.val X.val
    rw [map_add br,LinearMap.add_apply]
  map_smul' r A := by
    apply LinearMap.ext
    intro X
    apply Subtype.ext
    change br (r • A.val) X.val = r • br A.val X.val
    rw [map_smul br,LinearMap.smul_apply]

theorem onRoot_apply (c : ClosedGroup G) (β : T →ₗ[ℝ] ℝ)
    (B : skewCentraliser G T) (X : rootSpace G T (-β)) :
    (onRoot c β B X).val = br B.val X.val := rfl

theorem onRoot_skew (c : ClosedGroup G) (h : β ≠ 0) (B : skewCentraliser G T) :
    onRoot c β B ∈ (parameterFrame G h).skew := by
  intro X Y
  rw [parameter_dot,parameter_dot,onRoot_apply,onRoot_apply,dot_apply,dot_apply,
    frob_br,(c.skew_iff.mp B.property.2).2,map_neg br,LinearMap.neg_apply,map_neg,mul_neg]

theorem Pair.acts (B : skewCentraliser G T) :
    d.system.Acts (onRoot d.closed α B) (onRoot d.closed (α+α) B) := by
  refine ⟨onRoot_skew d.closed d.ne _,onRoot_skew d.closed (ne_of_positive d.long) _,
    fun z => ?_⟩
  apply LinearMap.ext
  intro X
  apply Subtype.ext
  simp only [LinearMap.sub_apply,mul_apply_eq_comp,Submodule.coe_sub,onRoot_apply,d.J_apply]
  rw [equivariant (d.closed.skew_iff.mp B.property.2).2,add_sub_cancel_right]

theorem Pair.neutral_le :
    LinearMap.range (onRoot d.closed α) ≤ d.system.normaliser := by
  rintro _ ⟨B,rfl⟩
  exact ⟨_,d.acts B⟩

theorem Pair.plane_neutral (X Y : rootSpace G T (-α)) :
    d.system.D (d.system.short.plane X Y) ∈ LinearMap.range (onRoot d.closed α) := by
  apply (Submodule.smul_mem_iff _ (by norm_num : (-2 : ℝ) ≠ 0)).mp
  refine ⟨⟨_,Strings.neutral d.toChamber d.ne X.property Y.property⟩,?_⟩
  apply LinearMap.ext
  intro W
  apply Subtype.ext
  rw [onRoot_apply,LinearMap.smul_apply,Submodule.coe_smul_of_tower]
  exact d.mult_D X Y W

theorem Pair.compatible : d.system.compatible :=
  fun X Y => d.neutral_le (d.plane_neutral X Y)

theorem Pair.image_le :
    d.system.image ≤ LinearMap.range (onRoot d.closed α) :=
  Submodule.map_le_iff_le_comap.mpr (d.system.short.test _ d.plane_neutral)

end QINilpotent.PaperII.DoubleWall
