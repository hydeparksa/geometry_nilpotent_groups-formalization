module

public import QINilpotent.PaperII.Shared.Increments

/-! The two parts of the motion along a homogeneous line. In the third
coordinate the difference between the right increment and its value at
the identity scales with both weights two and three, so is zero. -/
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

structure MotionLine (C : ThirdLayer S H) (B : G ≃ G) (A : G →* G)
    (j : ℕ) (b : ℝ → G) : Prop where
  one : B 1 = 1
  line : Homogeneous D j b
  vertical : ∀ t, P.p (A (b t)) = 0
  past : ∀ t, transferred C B A (b t)
  left : ∀ t, LeftMotion C B (b t)

namespace MotionLine
variable (h : MotionLine C B A j b)
include h

theorem read (t : ℝ) (x : G) : S.read (increment B x (b t)) = S.read (B (b t)) :=
  ((h.left t).right h.one (h.vertical t) (h.past t) x).2.1

theorem central (t : ℝ) (x : G) : C.z (increment B x (b t)) =
    C.z (B (b t)) - S.read (B (b t)) (P.p (B x)) + S.read (A (b t)) (P.p (A x)) :=
  ((h.left t).right h.one (h.vertical t) (h.past t) x).2.2

theorem add_right (x : G) (s t : ℝ) :
    S.read (increment B x (b (s+t))) =
      S.read (increment B x (b s)) + S.read (increment B x (b t)) ∧
    C.z (increment B x (b (s+t))) =
      C.z (increment B x (b s)) + C.z (increment B x (b t)) := by
  obtain ⟨w,z⟩ := LeftMotion.add h.left h.one h.line s t
  have a : S.read (A (b (s+t))) = S.read (A (b s)) + S.read (A (b t)) := by
    rw [h.line.add,map_mul,C.add₂ (h.vertical s) (h.vertical t)]
  constructor
  · rw [h.read,h.read,h.read,w]
  · rw [h.central,h.central,h.central,w,z,a,LinearMap.add_apply,LinearMap.add_apply]
    abel

variable [IsIsometricSMul G G] [LocallyCompactSpace G] [IsTopologicalGroup G]

theorem scale₂ (hf : LipschitzWith K B) (x : G) (r : ℝ) (hr : 0 < r) :
    S.read (increment B x (D.δ r (b 1))) = (r^2) • S.read (increment B x (b 1)) := by
  ext a
  apply scale_increment hf h.line (S.cont a) (k := 2)
  · intro s hs y
    rw [C.scale₂ s hs]
    rfl
  · apply real_parameter
    · exact (S.cont a).comp (continuous_const.mul
        (hf.continuous.comp (continuous_const.mul h.line.cont)))
    · intro s t
      rw [(h.add_right x s t).1]
      rfl
  · exact hr

theorem scale₃ (hf : LipschitzWith K B) (x : G) (r : ℝ) (hr : 0 < r) :
    C.z (increment B x (D.δ r (b 1))) = (r^3) • C.z (increment B x (b 1)) := by
  apply scale_increment hf h.line C.cz C.scale₃ _ r hr
  apply real_parameter
  · exact C.cz.comp (continuous_const.mul (hf.continuous.comp (continuous_const.mul h.line.cont)))
  · exact fun s t => (h.add_right x s t).2

theorem difference (hf : LipschitzWith K B)
    (graded : ∀ r : ℝ, 0 < r → ∀ u, A (D.δ r u) = D.δ r (A u)) (x : G) :
    C.z (increment B x (b 1)) = C.z (B (b 1)) := by
  let d (u : G) := C.z (increment B x u) - C.z (B u)
  have f (t : ℝ) : d (b t) =
      S.read (A (b t)) (P.p (A x)) - S.read (B (b t)) (P.p (B x)) := by
    unfold d
    rw [h.central]
    abel
  have w (r : ℝ) (hr : 0 < r) : S.read (B (D.δ r (b 1))) = (r^2) • S.read (B (b 1)) := by
    simpa only [increment,one_mul,h.one,inv_one] using h.scale₂ hf 1 r hr
  have z (r : ℝ) (hr : 0 < r) : C.z (B (D.δ r (b 1))) = (r^3) • C.z (B (b 1)) := by
    simpa only [increment,one_mul,h.one,inv_one] using h.scale₃ hf 1 r hr
  have wt (r : ℝ) (hr : 0 < r) : (r^3) • d (b 1) = (r^2) • d (b 1) := by
    calc
      _ = d (D.δ r (b 1)) := by unfold d; rw [smul_sub,h.scale₃ hf x r hr,z r hr]
      _ = _ := by
        rw [h.line.scale r hr,f,← h.line.scale r hr,graded r hr,C.scale₂ r hr,w r hr,
          f 1,smul_sub,LinearMap.smul_apply,LinearMap.smul_apply]
  apply sub_eq_zero.mp
  by_contra hn
  have ne : (2 : ℝ)^3 ≠ 2^2 := by norm_num
  exact ne (smul_left_injective ℝ hn (wt 2 (by norm_num)))

theorem identify (hf : LipschitzWith K B) {o : G} (hl : limitAt D B o A) :
    C.q (increment B o (b 1)) = C.q (A (b 1)) := by
  have p := ((h.left 1).right h.one (h.vertical 1) (h.past 1) o).1
  refine C.fibres.mpr ⟨p.trans (h.vertical 1).symm,?_,
    identify_increment hl C.cz C.scale₃ _ (h.scale₃ hf o)⟩
  ext a
  apply identify_increment hl (S.cont a) (k := 2)
  · intro r hr y
    rw [C.scale₂ r hr]
    rfl
  · intro r hr
    rw [h.scale₂ hf o r hr]
    rfl

/-- Identification at one point gives both identities of red:shifts
at every point. The parameter is absorbed into the chosen generator. -/
theorem shifts (hf : LipschitzWith K B) {o : G} (hl : limitAt D B o A)
    (graded : ∀ r : ℝ, 0 < r → ∀ u, A (D.δ r u) = D.δ r (A u)) (x : G) :
    C.q (B (x * b 1)) = C.q (B x) * C.q (A (b 1)) ∧
    C.q (B (b 1 * x)) = C.q (A (b 1)) * C.q (B x) := by
  have same (y : G) : C.q (increment B y (b 1)) = C.q (B (b 1)) :=
    C.fibres.mpr ⟨((h.left 1).right h.one (h.vertical 1) (h.past 1) y).1.trans
      ((h.left 1).vertical h.one).symm, h.read 1 y, h.difference hf graded y⟩
  have eq := (same o).symm.trans (h.identify hf hl)
  rw [← eq, (h.left 1).left h.one]
  have right := same x
  rw [increment,map_mul C.q,map_inv,inv_mul_eq_iff_eq_mul] at right
  exact ⟨right,rfl⟩

end MotionLine
end QINilpotent.PaperII
