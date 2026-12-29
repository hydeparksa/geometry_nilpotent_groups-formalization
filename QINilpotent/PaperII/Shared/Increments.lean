module

public import QINilpotent.PaperII.Shared.ThirdLayer

/-! Paper II §2, red:shifts. Compute right increments from the motion
on the left and the already transferred commutator. We keep the original
differential A throughout, so there is no change of the target coordinates. -/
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

namespace LeftMotion

theorem vertical (h : LeftMotion C B u) (one : B 1 = 1) : P.p (B u) = 0 := by
  simpa only [one,mul_one,P.one] using h.proj 1

theorem relative (h : LeftMotion C B u) (one : B 1 = 1) (x : G) :
    P.p ((B x)⁻¹ * B (u*x)) = 0 ∧
    S.read ((B x)⁻¹ * B (u*x)) = S.read (B u) ∧
    C.z ((B x)⁻¹ * B (u*x)) = C.z (B u) - S.read (B u) (P.p (B x)) := by
  have inv : B.symm 1 = 1 := B.injective (by rw [Equiv.apply_symm_apply,one])
  refine ⟨by rw [P.add,P.inv,h.proj,neg_add_cancel],?_,?_⟩
  · simpa only [SecondLayer.w,shift,Equiv.symm_apply_apply,inv,inv_one,one_mul,mul_one]
      using h.second (B x)
  · simpa only [ThirdLayer.relative,SecondLayer.w,shift,Equiv.symm_apply_apply,inv,inv_one,
      one_mul,mul_one] using h.third (B x)

theorem left (h : LeftMotion C B u) (one : B 1 = 1) (x : G) :
    C.q (B (u*x)) = C.q (B u) * C.q (B x) := by
  obtain ⟨p,w,z⟩ := h.relative one x
  have hu := h.vertical one
  have eq : C.q ((B x)⁻¹ * B (u*x)) = C.q ((B x)⁻¹ * B u * B x) := by
    refine C.fibres.mpr ⟨?_,w.trans (C.conj₂ hu _).symm,z.trans (C.conj₃ hu _).symm⟩
    rw [p,P.add,P.add,P.inv,hu,add_zero,neg_add_cancel]
  rw [map_mul C.q,map_mul C.q _ (B x),map_mul C.q (B x)⁻¹ (B u),mul_assoc] at eq
  exact mul_left_cancel eq

theorem right (h : LeftMotion C B u) (one : B 1 = 1)
    (hu : P.p (A u) = 0) (ht : transferred C B A u) (x : G) :
    P.p (increment B x u) = 0 ∧ S.read (increment B x u) = S.read (B u) ∧
    C.z (increment B x u) =
      C.z (B u) - S.read (B u) (P.p (B x)) + S.read (A u) (P.p (A x)) := by
  obtain ⟨p,w,z⟩ := h.relative one x
  have hp : P.p (increment B x u) = 0 := by
    rw [increment,P.add,← S.proj (S.compare (C.higher hu ht) x), ← P.add,p]
  have eq : C.q (increment B x u * A (swapFactor x u)) = C.q ((B x)⁻¹ * B (u*x)) := by
    have hh := ht x (x*u)
    rw [swapFactor,mul_inv_cancel_left] at hh
    rw [increment,map_mul C.q,map_mul C.q,map_mul C.q (B x)⁻¹ (B (u*x)),mul_assoc,hh]
    rfl
  obtain ⟨_,ew,ez⟩ := C.fibres.mp eq
  obtain ⟨pc,wc,zc⟩ := C.swap_coordinates hu x
  rw [C.add₂ hp pc,wc,add_zero,w] at ew
  rw [C.add₃ hp pc,zc,z,← sub_eq_add_neg,sub_eq_iff_eq_add] at ez
  exact ⟨hp,ew,ez⟩

theorem add (h : ∀ t, LeftMotion C B (b t)) (one : B 1 = 1)
    (hb : Homogeneous D j b) (s t : ℝ) :
    S.read (B (b (s+t))) = S.read (B (b s)) + S.read (B (b t)) ∧
    C.z (B (b (s+t))) = C.z (B (b s)) + C.z (B (b t)) := by
  have hs := (h s).vertical one
  have ht := (h t).vertical one
  have eq := (h s).left one (b t)
  rw [← hb.add, ← map_mul C.q] at eq
  have f := (C.fibres.mp eq).2
  exact ⟨f.1.trans (C.add₂ hs ht),f.2.trans (C.add₃ hs ht)⟩

end LeftMotion
end QINilpotent.PaperII
