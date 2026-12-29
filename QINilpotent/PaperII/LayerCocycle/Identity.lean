module

public import QINilpotent.PaperII.SerreLayers.Principle

/-! The scalar cocycle calculation in split:layers. A symmetric invariant form on the model is only needed to match the bracket with the extra letter. -/
@[expose] public section
namespace QINilpotent.PaperII.Serre
open Module Set LieAlgebra

variable {K ι L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    {i j k : ι} {x y z : L} {n m : ℕ} {a b : ℤ}
    {A : Datum ι}
    {u v w : Positive K A} {D : LieDerivation K (Positive K A) (Positive K A)}
    [DecidableEq ι] {d e f : ι → ℤ}
variable {o : ι} {p q : (ι → ℤ) → Prop}
variable {l : ℤ} {φ : Positive K A →ₗ[K] K}

structure TraceTest (o : ι) (l : ℤ) (φ : Positive K A →ₗ[K] K) where
  B : Positive K A →ₗ[K] Positive K A →ₗ[K] K
  symm : ∀ x y, B x y = B y x
  inv : ∀ x y z, B ⁅x,y⁆ z = B x ⁅y,z⁆
  old : ∀ i : Node o, ∀ x ∈ layer K A o l, φ ⁅gen K A i.val,x⁆ = 0
  extra : ∀ x ∈ layer K A o (l-1), φ ⁅gen K A o,x⁆ = B (gen K A o) x

namespace TraceTest
variable (t : TraceTest o l φ)

theorem skew (x y z : Positive K A) : t.B y ⁅x,z⁆ = -t.B ⁅x,y⁆ z := by
  rw [← t.inv,← lie_skew y x,map_neg,LinearMap.neg_apply]

theorem identity (p : 0 < a) (h : u ∈ layer K A o a) :
    ∀ b, 0 < b → a+b = l → ∀ v ∈ layer K A o b, φ ⁅u,v⁆ = (a:K) * t.B u v := by
  refine layer_induction (fun d x => ∀ e, 0 < e → d+e = l → ∀ y ∈ layer K A o e,
    φ ⁅x,y⁆ = (d:K) * t.B x y) ?_ ?_ ?_ ?_ ?_ ?_ p h
  · intro b _ e y hy
    rw [Int.cast_one,one_mul]
    exact t.extra y (by rwa [show l-1 = b by omega])
  · intro a b _ _ y _
    simp
  · intro a x z hx hz b q e y hy
    rw [add_lie,map_add,hx _ q e y hy,hz _ q e y hy,map_add,LinearMap.add_apply,mul_add]
  · intro a c x hx b q e y hy
    rw [smul_lie,map_smul,hx _ q e y hy,map_smul,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,
      mul_left_comm]
  · intro a _ i x hx ih b q e y hy
    have m : ⁅x,y⁆ ∈ layer K A o l := e ▸ layer_lie hx hy
    rw [lie_lie,map_sub,t.old i _ m,zero_sub,ih _ q e _ (layer_step i hy),t.skew,mul_neg,neg_neg]
  · intro a b ha hb x hx y hy ix iy c hc e z hz
    rw [lie_lie,map_sub,ix _ (add_pos hb hc) (by omega) _ (layer_lie hy hz),
      iy _ (add_pos ha hc) (by omega) _ (layer_lie hx hz),t.skew x y z,← t.inv x y z,
      Int.cast_add,add_mul,mul_neg,sub_neg_eq_add]

end TraceTest

end QINilpotent.PaperII.Serre
