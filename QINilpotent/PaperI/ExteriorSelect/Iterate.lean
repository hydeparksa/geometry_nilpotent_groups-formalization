module

public import QINilpotent.PaperI.ExteriorSelect.Measuring

/-! The two markings on an exterior commutator. The first is
intertwined exactly, while the second requires a choice of lift. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set Module Filter Topology


namespace Exterior
open Mark Detection Scaling Loops
variable {M U : Type*} [LieRing M] [LieAlgebra ℝ M] [AddCommGroup U] [Module ℝ U]
    {I : LieIdeal ℝ M} (V : Piece I (second I) U) (p : Dual ℝ M)
    (kill : ∀ a ∈ fourth I, p a = 0)
    {n : ℕ} (A : Ordered.Diagonal (tensor V p) (Fin n))
variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {B : L →ₗ[ℝ] M}
    (b : FirstMap e B I) (hc : Central I)
    (image : ∀ a v, V.act B a v ∈ (tensor V p).first)
variable (X : L) (i : Fin n)
variable (m : Measurement V p A B X i) (J : SecondMark e I B)
    {Y : L} (hy : Y ∈ FirstMap.inner B I)

include b hy

theorem inner_iterate (j : ℕ) : ((e.ad X) ^ j) Y ∈ FirstMap.inner B I := by
  induction j with
  | zero => rw [pow_zero]; exact hy
  | succ j ih => rw [pow_succ']; exact b.ideal X ih

theorem a_iterate (j : ℕ) :
    V.p (B (((e.ad X) ^ j) Y)) = (V.act B X ^ j) (V.p (B Y)) := by
  induction j with
  | zero => rw [pow_zero,pow_zero]; rfl
  | succ j ih =>
    rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,
      b.intertwine V X (inner_iterate b X hy _),ih]

include kill hc image

omit b in
theorem second_ad {z : M} (hz : z ∈ I) (he : V.p (B Y) = V.p z) :
    psi V p (J.ref (e.ad X Y)) = psi V p ⁅B X,z⁆ := by
  have hh : J.ref Y - z ∈ second I :=
    (V.zero _ (I.sub_mem (J.inner hy) hz)).mp (by rw [map_sub,J.agree,he,sub_self])
  have hs := no_second V p kill hc image X hh
  rw [lie_sub,map_sub,sub_eq_zero] at hs
  have hx : ⁅J.ref X - B X,J.ref Y⁆ ∈ third I := by
    rw [← lie_skew]
    exact (third I).neg_mem (LieSubmodule.lie_mem_lie (J.inner hy) (J.first X))
  rw [sub_lie] at hx
  have ht := (third I).add_mem (J.ad X Y) hx
  rw [sub_add_sub_cancel] at ht
  rw [← hs]
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact LinearMap.ext (fun u => Powers.secondRow_kill V p kill u ht)

theorem second_iterate {z : M} (hz : z ∈ I) (he : V.p (B Y) = V.p z)
    {k : ℕ} (hk : 1 ≤ k) :
    psi V p (J.ref (((e.ad X) ^ k) Y)) = psi V p ((bracket M (B X) ^ k) z) := by
  cases k with
  | zero => omega
  | succ k =>
    rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,bracket_apply]
    apply second_ad V p kill hc image X J (inner_iterate b X hy _) (R_iterate _ hz _)
    rw [a_iterate V b X hy,V_iterate V X hz,he]

include A in
theorem shifted_passive (hY : V.p (B Y) = A.s i) (j : ℕ) :
    V.p (B (((e.ad X) ^ (j+1)) Y)) ∈ (tensor V p).common := by
  rw [a_iterate V b X hy,hY,pow_succ',mul_apply_eq_comp]
  apply passive_image V p kill A hc image
  cases j with
  | zero => rw [pow_zero]; exact A.s_mem _
  | succ j => rw [pow_succ',mul_apply_eq_comp]; exact image _ _

end Exterior

end QINilpotent.PaperI
