module

public import QINilpotent.PaperII.Shared.LayerInduction

/-! The elements for which both translations transfer form a closed
subgroup. Its normal core gives the bracket comparison. -/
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

omit [MetricSpace G] [TopologicalSpace H] in
def shiftGroup (F : G → H) (a : G →* H) : Subgroup G where
  carrier := {u | ∀ x, F (x*u) = F x * a u ∧ F (u*x) = a u * F x}
  one_mem' := by simp
  mul_mem' := by
    intro u v hu hv x
    constructor
    · rw [← mul_assoc,(hv _).1,(hu _).1,map_mul,mul_assoc]
    · rw [mul_assoc,(hu _).2,(hv _).2,map_mul,mul_assoc]
  inv_mem' := by
    intro u hu x
    constructor
    · rw [map_inv,eq_mul_inv_iff_mul_eq,← (hu _).1,inv_mul_cancel_right]
    · rw [map_inv,eq_inv_mul_iff_mul_eq,← (hu _).2,mul_inv_cancel_left]

theorem shiftGroup_closed [IsTopologicalGroup G] [IsTopologicalGroup H] [T2Space H]
    {F : G → H} {a : G →* H} (hf : Continuous F) (ha : Continuous a) :
    IsClosed (shiftGroup F a : Set G) := by
  change IsClosed {u | ∀ x, F (x*u) = F x * a u ∧ F (u*x) = a u * F x}
  rw [Set.ofPred_forall]
  apply isClosed_iInter
  intro x
  exact (isClosed_eq (hf.comp (continuous_const.mul continuous_id)) (continuous_const.mul ha)).inter
    (isClosed_eq (hf.comp (continuous_id.mul continuous_const)) (ha.mul continuous_const))

def identified (C : ThirdLayer S H) (B : G ≃ G) (A : G →* G) :=
  shiftGroup (C.q ∘ B) (C.q.comp A)

theorem limitAt.lip [IsIsometricSMul G G] {o : G} (hl : limitAt D B o A)
    (hf : LipschitzWith K B) : LipschitzWith K A := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  apply le_of_tendsto_of_tendsto ((hl u).dist (hl v)) tendsto_const_nhds
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (rescale_lip D hf o (show 0 < r from hr)).dist_le_mul u v

theorem Homogeneous.vertical (hb : Homogeneous D j b)
    (hj : 2 ≤ j) (ca : Continuous A)
    (graded : ∀ r : ℝ, 0 < r → ∀ u, A (D.δ r u) = D.δ r (A u)) (t : ℝ) :
    P.p (A (b t)) = 0 := by
  have lin := real_parameter (f := fun s => P.p (A (b s))) (P.cont.comp (ca.comp hb.cont))
    (fun s t => by rw [hb.add,map_mul,P.add])
  have eq := P.scale (by norm_num : (0 : ℝ) < 2) (A (b 1))
  rw [← graded 2 (by norm_num),hb.scale 2 (by norm_num),mul_one,lin] at eq
  have hz : P.p (A (b 1)) = 0 := by
    by_contra hn
    have ne : (2 : ℝ) < 2^j := lt_of_lt_of_le (by norm_num : (2 : ℝ) < 2^2)
      (pow_le_pow_right₀ (by norm_num) hj)
    exact ne.ne' (smul_left_injective ℝ hn eq)
  rw [lin t,hz,smul_zero]

theorem identified.bracket (h : u ∈ (identified C B A).normalCore)
    (zero : P.p (A u) = 0) (x : G) :
    S.read (A u) (P.p (B x)) = S.read (A u) (P.p (A x)) := by
  have hu := (identified C B A).normalCore_le h
  have mem : x⁻¹*u*x ∈ identified C B A := by simpa using h x⁻¹
  have left : C.q (B (u*x)) = C.q (A u) * C.q (B x) := (hu x).2
  have right : C.q (B (x*(x⁻¹*u*x))) = C.q (B x) * C.q (A (x⁻¹*u*x)) := (mem x).1
  rw [← mul_assoc x, ← mul_assoc, mul_inv_cancel,one_mul,left] at right
  have eq : C.q ((B x)⁻¹ * A u * B x) = C.q ((A x)⁻¹ * A u * A x) := by
    rw [map_mul C.q,map_mul C.q,map_inv,mul_assoc,right,inv_mul_cancel_left,
      map_mul A,map_mul A,map_inv]
  have z := (C.fibres.mp eq).2.2
  rw [C.conj₃ zero,C.conj₃ zero] at z
  exact sub_right_inj.mp z

end QINilpotent.PaperII
