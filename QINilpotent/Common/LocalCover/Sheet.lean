module

public import QINilpotent.Common.LocalCover.Cancel

/-! A single local section at the identity trivialises every fibre. Subtract the lift of the displacement from the centre, then add it back. -/
@[expose] public section
namespace QINilpotent.LocalCover
open Module Set Filter Topology Metric
open Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {F : E → G} {R : E → E → E}
    (zero : F 0 = 1) (neg : ∀ x, F (-x) = (F x)⁻¹) (loc : IsLocalHomeomorph F)
    (cont : Continuous (Function.uncurry R)) (unit : ∀ x, R x 0 = x)
    (mul : ∀ x y, F (R x y) = F x * F y)

omit [IsTopologicalGroup G] in
include neg loc cont unit mul in
theorem sheet (g : G) {U : Set G} (s : U → E) (hs : Continuous s)
    (sec : ∀ z, F (s z) = g⁻¹ * z.val) :
    ∃ H : F ⁻¹' U ≃ₜ U × (F ⁻¹' {g}), ∀ x, (H x).1.val = F x := by
  let π := U.restrictPreimage F
  have hp : Continuous π := (loc.continuous.comp continuous_subtypeVal).subtype_mk _
  have sub (x : F ⁻¹' U) : F (R x.val (-(s (π x)))) = g := by
    rw [mul,neg,sec,mul_inv_rev,inv_inv]
    change F x * ((F x)⁻¹ * g) = g
    rw [mul_inv_cancel_left]
  let back := fun y : U × (F ⁻¹' {g}) => R y.2.val (s y.1)
  have he (y : U × (F ⁻¹' {g})) : F (back y) = y.1.val := by
    have hg : F y.2.val = g := y.2.property
    unfold back
    rw [mul,hg,sec,mul_inv_cancel_left]
  let lift : U × (F ⁻¹' {g}) → F ⁻¹' U := fun y => ⟨back y,show F (back y) ∈ U by
    rw [he]; exact y.1.property⟩
  let L : (F ⁻¹' U) → U × (F ⁻¹' {g}) :=
    fun x => (π x,⟨R x.val (-(s (π x))),sub x⟩)
  have cl : Continuous L := hp.prodMk
    ((cont.comp (continuous_subtypeVal.prodMk (hs.comp hp).neg)).subtype_mk _)
  have cr : Continuous lift :=
    (cont.comp (continuous_snd.subtypeVal.prodMk (hs.comp continuous_fst))).subtype_mk _
  refine ⟨{ toFun := L, invFun := lift, continuous_toFun := cl, continuous_invFun := cr,
            left_inv := ?_, right_inv := ?_ },fun _ => rfl⟩
  · intro x
    apply Subtype.ext
    change R (R x.val (-(s (π x)))) (s (π x)) = x.val
    simpa only [neg_neg] using cancel neg loc cont unit mul x.val (-(s (π x)))
  intro y
  have hy : π (lift y) = y.1 := Subtype.ext (he y)
  apply Prod.ext hy
  apply Subtype.ext
  change R (R y.2.val (s y.1)) (-(s (π (lift y)))) = y.2.val
  rw [hy,cancel neg loc cont unit mul]

end QINilpotent.LocalCover
