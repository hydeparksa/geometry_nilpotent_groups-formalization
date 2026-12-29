module

public import QINilpotent.PaperII.Shared.Weights

/-! The two quotient maps in red:shift. On the vertical subgroup the
coordinates add, and conjugation changes only the third coordinate.
We use the convention [a,v] for the readout of the second layer. -/
@[expose] public section
namespace QINilpotent.PaperII
open Filter Topology NNReal

variable {G L V Z Q H : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {e : ExpChart G L} {D : Dilations G} {P : Horizontal e D V}
    [Group Q] [Group H]

structure ThirdLayer (S : SecondLayer P Q Z) (H : Type*) [Group H] [TopologicalSpace H] where
  q : G →* H
  cq : Continuous q
  z : G → Z
  cz : Continuous z
  fibres : ∀ {g h}, q g = q h ↔ P.p g = P.p h ∧ S.read g = S.read h ∧ z g = z h
  lower : ∀ {g}, P.p g = 0 → S.read g = 0 → S.q g = 1
  scale₂ : ∀ r : ℝ, 0 < r → ∀ g, S.read (D.δ r g) = (r^2) • S.read g
  scale₃ : ∀ r : ℝ, 0 < r → ∀ g, z (D.δ r g) = (r^3) • z g
  add₂ : ∀ {g h}, P.p g = 0 → P.p h = 0 → S.read (g*h) = S.read g + S.read h
  add₃ : ∀ {g h}, P.p g = 0 → P.p h = 0 → z (g*h) = z g + z h
  conj₂ : ∀ {g}, P.p g = 0 → ∀ x, S.read (x⁻¹*g*x) = S.read g
  conj₃ : ∀ {g}, P.p g = 0 → ∀ x, z (x⁻¹*g*x) = z g - S.read g (P.p x)

variable [TopologicalSpace H] {S : SecondLayer P Q Z} (C : ThirdLayer S H)
    {A : G →* G} {B : G ≃ G} {u : G}

/-- The factor on the right when the order of x and u is exchanged. -/
def swapFactor (x u : G) := (x*u)⁻¹ * (u*x)

omit [MetricSpace G] in
theorem swapFactor_eq (x u : G) : u * swapFactor x u = x⁻¹*u*x := by
  unfold swapFactor
  group

/-- The induction hypothesis as applied to the commutator. -/
def transferred (B : G ≃ G) (A : G →* G) (u : G) : Prop :=
  ∀ x y, C.q (B (y * swapFactor x u)) = C.q (B y) * C.q (A (swapFactor x u))

namespace ThirdLayer

theorem swap_coordinates (h : P.p (A u) = 0) (x : G) :
    P.p (A (swapFactor x u)) = 0 ∧ S.read (A (swapFactor x u)) = 0 ∧
    C.z (A (swapFactor x u)) = -S.read (A u) (P.p (A x)) := by
  have eq := congrArg A (swapFactor_eq x u)
  rw [map_mul,map_mul A _ x,map_mul A x⁻¹ u,map_inv] at eq
  have p := congrArg P.p eq
  simp only [P.add,P.inv,h,zero_add,add_zero,neg_add_cancel] at p
  have w := congrArg S.read eq
  rw [C.add₂ h p,C.conj₂ h] at w
  have z := congrArg C.z eq
  rw [C.add₃ h p,C.conj₃ h,sub_eq_add_neg] at z
  exact ⟨p,add_left_cancel (w.trans (add_zero _).symm),add_left_cancel z⟩

theorem higher (h : P.p (A u) = 0) (ht : transferred C B A u) : S.higher B u := by
  intro x y
  obtain ⟨ph,wh,_⟩ := C.swap_coordinates h x
  have same : C.q ((B (y * swapFactor x u))⁻¹ * (B y * A (swapFactor x u))) = C.q 1 := by
    rw [map_mul C.q,map_inv,map_mul C.q,ht,inv_mul_cancel,map_one]
  have zero := C.fibres.mp same
  have id : S.read 1 = 0 := by
    have d := C.add₂ P.one P.one
    rw [one_mul] at d
    exact add_left_cancel ((add_zero _).trans d).symm
  have ker := C.lower (zero.1.trans P.one) (zero.2.1.trans id)
  rw [map_mul S.q,map_inv,map_mul S.q,C.lower ph wh,mul_one,inv_mul_eq_one] at ker
  exact ker

/-- The relative third coordinate of the conjugated translation. -/
def relative (B : G ≃ G) (u x : G) := C.z (x⁻¹ * shift B u x)

end ThirdLayer

/-- This is exactly the conclusion of translation_coordinates for a fixed u. -/
structure LeftMotion (B : G ≃ G) (u : G) : Prop where
  proj : ∀ x, P.p (B (u*x)) = P.p (B x)
  second : ∀ x, S.w B u x = S.w B u 1
  third : ∀ x, C.relative B u x = C.relative B u 1 - S.w B u 1 (P.p x)

end QINilpotent.PaperII
