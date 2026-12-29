module

public import QINilpotent.PaperII.Shared.LeafAction

/-! Paper II §2, red:shift. Isolate the part of the descending induction
needed to obtain the coordinate form of a left translation for one fixed
element. The quotient q₂ retains p and the brackets with layer two. -/
@[expose] public section
namespace QINilpotent.PaperII
open MeasureTheory Measure Metric NNReal

variable {G L V Z Q : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {e : ExpChart G L} {D : Dilations G} {P : Horizontal e D V}
    {E : Submodule ℝ V} {R : Triple V Z}
    {K J : ℝ≥0} {B : G ≃ G} {b : G} {j : ℕ} [Group Q]

structure SecondLayer (P : Horizontal e D V) (Q Z : Type*) [Group Q]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] where
  q : G →* Q
  read : G → V →ₗ[ℝ] Z
  cont : ∀ a, Continuous (fun g => read g a)
  proj : ∀ {g h}, q g = q h → P.p g = P.p h
  layer : ∀ {g h}, q g = q h → read g = read h

namespace SecondLayer
variable (S : SecondLayer P Q Z)

def w (B : G ≃ G) (b x : G) := S.read (x⁻¹ * shift B b x)

/-- In the two-step quotient the higher commutator contributes nothing
after applying B. The formula is only required for right translation by
the commutator comparing b*y with y*b. -/
def higher (B : G ≃ G) (b : G) : Prop :=
  ∀ y x, S.q (B (x*((y*b)⁻¹*(b*y)))) = S.q (B x)

theorem compare (h : S.higher B b) (y : G) : S.q (B (b*y)) = S.q (B (y*b)) := by
  simpa only [mul_inv_cancel_left] using h y (y*b)

variable [IsIsometricSMul G G] [LocallyCompactSpace G]

theorem bound (hf : LipschitzWith K B) (h : S.higher B b) (a : V) :
    ∃ C : ℝ, ∀ x, ‖S.w B b x a‖ ≤ C := by
  obtain ⟨C,hC⟩ := (compact_ball_one D ((K : ℝ) * dist b 1)).exists_bound_of_continuousOn
    (S.cont a).continuousOn
  refine ⟨C,fun x => ?_⟩
  obtain ⟨y,rfl⟩ := B.surjective x
  have eq : S.q ((B y)⁻¹ * shift B b (B y)) = S.q ((B y)⁻¹ * B (y*b)) := by
    rw [shift,Equiv.symm_apply_apply,map_mul S.q,map_mul S.q,S.compare h]
  rw [w,S.layer eq]
  apply hC
  rw [mem_closedBall,← dist_mul_left (B y),mul_inv_cancel_left,mul_one]
  have bd := hf.dist_le_mul (y*b) (y*1)
  rw [dist_mul_left,mul_one] at bd
  exact bd

end SecondLayer

variable [IsTopologicalGroup G] [IsIsometricSMul G G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    {μ : Measure G} [IsHaarMeasure μ]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ Z]
    (T : Triangular e) (S : SecondLayer P Q Z)

include T in
theorem translation_coordinates (hf : LipschitzWith K B) (hi : LipschitzWith J B.symm)
    (ha : ∀ᵐ x ∂μ, ∃ a : V →ₗ[ℝ] V, blockAt P B x a ∧ E.map a = E)
    (hb : b ∈ P.I E) (hj : 2 ≤ j) (hs : powerScale D j b)
    (hc : R.common = ⊥) (gen : generates P)
    (higher : S.higher B b) {z : G → Z}
    (contact : ContactLines μ P R (displacement P B b) (S.w B b) z)
    (branch : (∀ a ∈ E, ∀ v ∈ E, ∀ y ∈ E, R.T a v y = 0) ∨
      ((∀ a ∈ E, ∀ v, ∀ y ∈ R.restricted E, R.T a v y = 0) ∧ affineLeaf P E (R.restricted E))) :
    (∀ y, P.p (B (b*y)) = P.p (B y)) ∧ (∀ x, S.w B b x = S.w B b 1) ∧
      (∀ x, z x = z 1 - S.w B b 1 (P.p x)) := by
  obtain ⟨leaves,normal,_,_⟩ := normal_closure T hf hi ha
  have hr : respects B (P.I E) := fun x y => (normal.iff x y).mp
  have eq := horizontal_shift T hr hb hf hi hj hs hc gen contact (S.bound hf higher)
    (fun y => S.proj (S.compare higher y))
    (branch.imp_right fun h => ⟨h.1,h.2.line leaves hf hi b⟩)
  refine ⟨eq,contact.fixed_translation gen (fun x => ?_)⟩
  rw [displacement,shift,eq,Equiv.apply_symm_apply,sub_self]

end QINilpotent.PaperII
