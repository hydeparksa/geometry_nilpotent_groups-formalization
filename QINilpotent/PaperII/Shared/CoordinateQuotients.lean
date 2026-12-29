module

public import QINilpotent.PaperII.Shared.TranslationTheorem
public import Mathlib.Topology.Algebra.Group.Quotient

/-! The two quotient groups in the translation comparison are determined
by the first three coordinates. We construct them as quotients of G,
so associativity of the product on the coordinate image is automatic. -/
@[expose] public section
namespace QINilpotent.PaperII
open Filter Topology NNReal

variable {G L V Z Q H : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {e : ExpChart G L} {D : Dilations G} {P : Horizontal e D V}
    [Group Q] [Group H] [TopologicalSpace H]
    {S : SecondLayer P Q Z} {C : ThirdLayer S H}
    {A : G →* G} {B : G ≃ G} {u : G} {b : ℝ → G} {j : ℕ} {K J : ℝ≥0}

variable {X : Type*} {f : G → X}

omit [MetricSpace G] in
theorem coordinate_normal
    (cong : ∀ a b c d, f a = f b → f c = f d → f (a*c) = f (b*d)) :
    (periods f).Normal := by
  constructor
  intro a ha b x
  have eq : f a = f 1 := by simpa using ha 1
  simpa [mul_assoc] using cong (x*(b*a)) (x*(b*1)) b⁻¹ b⁻¹
    (cong x x _ _ rfl (cong _ _ _ _ rfl eq)) rfl

omit [MetricSpace G] in
theorem coordinate_eq
    (cong : ∀ a b c d, f a = f b → f c = f d → f (a*c) = f (b*d)) (x y : G) :
    (x : G ⧸ periods f) = y ↔ f x = f y := by
  rw [QuotientGroup.eq]
  constructor
  · intro h
    simpa using (h x).symm
  · intro h z
    simpa using cong z z (x⁻¹*y) (x⁻¹*x) rfl (cong x⁻¹ x⁻¹ y x rfl h.symm)

variable [FiniteDimensional ℝ V] {R : Triple V Z}

structure Truncation (P : Horizontal e D V) (R : Triple V Z) where
  w : G → V →L[ℝ] Z
  z : G → Z
  cw : Continuous w
  cz : Continuous z
  scale₂ : ∀ r : ℝ, 0 < r → ∀ g, w (D.δ r g) = (r^2) • w g
  scale₃ : ∀ r : ℝ, 0 < r → ∀ g, z (D.δ r g) = (r^3) • z g
  product : ∀ x y, (P.p (x*y),w (x*y),z (x*y)) =
    bch R (P.p x,w x,z x) (P.p y,w y,z y)

namespace Truncation
variable (U : Truncation P R)

def pair (x : G) := (P.p x,U.w x)
def triple (x : G) : Coords V Z := (P.p x,U.w x,U.z x)

theorem congr₂ (x y a b : G) (h : U.pair x = U.pair y) (k : U.pair a = U.pair b) :
    U.pair (x*a) = U.pair (y*b) := by
  have eq (x a : G) : U.pair (x*a) =
      (P.p x + P.p a,U.w x + U.w a + (1/2 : ℝ) • cross R (P.p x) (P.p a)) :=
    congrArg (fun c : Coords V Z => (c.1,c.2.1)) (U.product x a)
  obtain ⟨px,wx⟩ := Prod.mk.inj h
  obtain ⟨pa,wa⟩ := Prod.mk.inj k
  rw [eq,eq,px,wx,pa,wa]

theorem congr₃ (x y a b : G) (h : U.triple x = U.triple y) (k : U.triple a = U.triple b) :
    U.triple (x*a) = U.triple (y*b) :=
  (U.product x a).trans ((congrArg₂ (bch R) h k).trans (U.product y b).symm)

theorem normal₂ : (periods U.pair).Normal := coordinate_normal U.congr₂
theorem normal₃ : (periods U.triple).Normal := coordinate_normal U.congr₃

attribute [instance] normal₂ normal₃

theorem closed₃ [IsTopologicalGroup G] : IsClosed (periods U.triple : Set G) :=
  periods_closed (P.cont.prodMk (U.cw.prodMk U.cz))

attribute [instance] closed₃

def second : SecondLayer P (G ⧸ periods U.pair) Z where
  q := QuotientGroup.mk' _
  read g := (U.w g).toLinearMap
  cont _ := U.cw.clm_apply continuous_const
  proj := fun {_ _} h => congrArg Prod.fst ((coordinate_eq U.congr₂ _ _).mp h)
  layer := fun {_ _} h => congrArg ContinuousLinearMap.toLinearMap
    (congrArg Prod.snd ((coordinate_eq U.congr₂ _ _).mp h))

theorem vertical_add {x y : G} (hx : P.p x = 0) (hy : P.p y = 0) :
    U.w (x*y) = U.w x + U.w y ∧ U.z (x*y) = U.z x + U.z y := by
  have eq := congrArg Prod.snd (U.product x y)
  simpa [bch,hx,hy] using eq

theorem conjugate {g : G} (hg : P.p g = 0) (x : G) :
    U.w (x⁻¹*g*x) = U.w g ∧ U.z (x⁻¹*g*x) = U.z g - U.w g (P.p x) := by
  let y := x⁻¹*g*x
  have hy : P.p y = 0 := by simp [y,P.add,P.inv,hg]
  have eq : x*y = g*x := by simp [y,mul_assoc]
  have aux := (U.product x y).symm.trans (eq ▸ U.product g x :
    (P.p (x*y),U.w (x*y),U.z (x*y)) = _)
  have ew := congrArg (fun c : Coords V Z => c.2.1) aux
  have ez := congrArg (fun c : Coords V Z => c.2.2) aux
  simp [bch,hg,hy] at ew ez
  rw [add_comm (U.w g)] at ew
  have w := add_left_cancel ew
  refine ⟨w,?_⟩
  rw [w] at ez
  change U.z y = _
  apply add_left_cancel (a := U.z x)
  apply add_right_cancel (b := (2 : ℝ)⁻¹ • U.w g (P.p x))
  rw [ez]
  module

def third : ThirdLayer U.second (G ⧸ periods U.triple) where
  q := QuotientGroup.mk' _
  cq := QuotientGroup.continuous_mk
  z := U.z
  cz := U.cz
  fibres := by
    intro x y
    rw [QuotientGroup.mk'_apply,QuotientGroup.mk'_apply,coordinate_eq U.congr₃]
    simp only [triple,Prod.mk.injEq,second,ContinuousLinearMap.coe_injective.eq_iff]
  lower := by
    intro g hp hw
    have eq := U.vertical_add P.one P.one
    have unit : U.w 1 = 0 := by simpa using eq.1.symm
    have zero : U.w g = 0 := ContinuousLinearMap.coe_injective hw
    change (QuotientGroup.mk' (periods U.pair)) g = 1
    rw [← map_one (QuotientGroup.mk' (periods U.pair)),QuotientGroup.mk'_apply,
      QuotientGroup.mk'_apply,coordinate_eq U.congr₂]
    simp only [pair,hp,zero,P.one,unit]
  scale₂ := fun r hr x => congrArg ContinuousLinearMap.toLinearMap (U.scale₂ r hr x)
  scale₃ := U.scale₃
  add₂ := fun hx hy => congrArg ContinuousLinearMap.toLinearMap (U.vertical_add hx hy).1
  add₃ := fun hx hy => (U.vertical_add hx hy).2
  conj₂ := fun h x => congrArg ContinuousLinearMap.toLinearMap (U.conjugate h x).1
  conj₃ := fun h x => (U.conjugate h x).2

theorem law : productLaw U.third R := fun x y => U.product x y

end Truncation
end QINilpotent.PaperII
