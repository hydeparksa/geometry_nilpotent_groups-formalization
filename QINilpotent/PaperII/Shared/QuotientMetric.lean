module

public import QINilpotent.PaperII.Shared.NormalClosure
public import Mathlib.Topology.Algebra.Group.Quotient

/-! Paper II §2, quotient geometry in red:normal and red:minimal.
Use the distance of a representative from the opposite coset. Only
left invariance of the ambient metric is needed. -/
@[expose] public section
namespace QINilpotent.PaperII
open Metric NNReal

variable {G : Type*} [Group G] [MetricSpace G] [IsIsometricSMul G G]
    (H : Subgroup G) [H.Normal]

noncomputable def cosetDist (a b : G ⧸ H) : ℝ :=
  Quotient.lift (fun g => infDist g (H : Set G)) (by
    intro x y h
    exact (infDist_on_coset (QuotientGroup.leftRel_apply.mp h)).symm) (a⁻¹*b)

theorem cosetDist_mk (x y : G) :
    cosetDist H x y = infDist (x⁻¹*y) (H : Set G) := rfl

theorem le_cosetDist (a : G ⧸ H) (y : G) (r : ℝ) :
    r ≤ cosetDist H a y ↔ ∀ x : G, (x : G ⧸ H) = a → r ≤ dist x y := by
  obtain ⟨u,rfl⟩ := QuotientGroup.mk_surjective a
  rw [cosetDist_mk,le_infDist ⟨1,H.one_mem⟩]
  constructor
  · intro h x hx
    have e := h (QuotientGroup.eq.mp hx.symm)
    rwa [dist_mul_left,dist_comm] at e
  · intro h z hz
    have e := h (u*z) (QuotientGroup.eq.mpr (by simpa using hz) |>.symm)
    rwa [← dist_mul_left u (u⁻¹*y) z,mul_inv_cancel_left,dist_comm]

theorem cosetDist_le (x y : G) : cosetDist H x y ≤ dist x y :=
  (le_cosetDist H x y _).mp le_rfl x rfl

theorem cosetDist_comm (a b : G ⧸ H) : cosetDist H a b = cosetDist H b a := by
  have aux (c d : G ⧸ H) : cosetDist H c d ≤ cosetDist H d c := by
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective c
    apply (le_cosetDist H d x _).mpr
    rintro y rfl
    rw [dist_comm]
    exact cosetDist_le H x y
  exact le_antisymm (aux a b) (aux b a)

theorem cosetDist_triangle (a b c : G ⧸ H) :
    cosetDist H a c ≤ cosetDist H a b + cosetDist H b c := by
  obtain ⟨z,rfl⟩ := QuotientGroup.mk_surjective c
  apply sub_le_iff_le_add'.mp
  apply (le_cosetDist H b z _).mpr
  rintro y rfl
  rw [sub_le_iff_le_add',← sub_le_iff_le_add]
  apply (le_cosetDist H a y _).mpr
  rintro x rfl
  exact sub_le_iff_le_add.mpr ((cosetDist_le H x z).trans (dist_triangle x y z))

@[instance_reducible] noncomputable def quotientMetric (hc : IsClosed (H : Set G)) : MetricSpace (G ⧸ H) :=
  MetricSpace.ofDistTopology (cosetDist H) (by
    intro a
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective a
    rw [cosetDist_mk,inv_mul_cancel]
    exact infDist_zero_of_mem H.one_mem)
    (cosetDist_comm H) (cosetDist_triangle H) (by
      intro s
      rw [← (QuotientGroup.isQuotientMap_mk H).isOpen_preimage,isOpen_iff]
      constructor
      · intro h a ha
        obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective a
        obtain ⟨r,hr,hb⟩ := h x ha
        refine ⟨r,hr,fun b lt => ?_⟩
        rw [cosetDist_comm] at lt
        by_contra hn
        apply lt.not_ge
        apply (le_cosetDist H b x r).mpr
        intro y hy
        exact le_of_not_gt fun hxy => hn (hy ▸ (show (y : G ⧸ H) ∈ s from hb hxy))
      · intro h x hx
        obtain ⟨r,hr,hb⟩ := h x hx
        refine ⟨r,hr,fun y hy => hb y ?_⟩
        rw [cosetDist_comm]
        exact (cosetDist_le H y x).trans_lt hy)
    (by
      intro a b h
      obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective a
      obtain ⟨y,rfl⟩ := QuotientGroup.mk_surjective b
      exact QuotientGroup.eq.mpr ((hc.mem_iff_infDist_zero ⟨1,H.one_mem⟩).mpr h))

variable {H} {B : G ≃ G} {K J : ℝ≥0}

omit [MetricSpace G] [IsIsometricSMul G G] [H.Normal] in
def carriesCosets.quotient (h : carriesCosets B H) : (G ⧸ H) ≃ (G ⧸ H) :=
  Quotient.congr B (by
    intro x y
    rw [QuotientGroup.leftRel_apply,QuotientGroup.leftRel_apply]
    change y ∈ {z | x⁻¹*z ∈ H} ↔ B y ∈ {z | (B x)⁻¹*z ∈ H}
    rw [← h x]
    refine ⟨fun hy => ⟨y,hy,rfl⟩,?_⟩
    rintro ⟨z,hz,eq⟩
    exact B.injective eq ▸ hz)

theorem carriesCosets.bilip (h : carriesCosets B H) (hc : IsClosed (H : Set G))
    (hf : LipschitzWith K B) (hi : LipschitzWith J B.symm) :
    letI := quotientMetric H hc
    LipschitzWith K h.quotient ∧ LipschitzWith J h.quotient.symm := by
  let _ := quotientMetric H hc
  have respect : respects B H := by
    intro x y hy
    exact QuotientGroup.eq.mp (congrArg h.quotient (QuotientGroup.eq.mpr hy))
  have inv : respects B.symm H := by
    intro x y hy
    exact QuotientGroup.eq.mp (congrArg h.quotient.symm (QuotientGroup.eq.mpr hy))
  constructor
  · apply LipschitzWith.of_dist_le_mul
    intro a b
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨y,rfl⟩ := QuotientGroup.mk_surjective b
    exact quotient_bound hf respect x y
  · apply LipschitzWith.of_dist_le_mul
    intro a b
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨y,rfl⟩ := QuotientGroup.mk_surjective b
    exact quotient_bound hi inv x y

end QINilpotent.PaperII
