module

public import QINilpotent.PaperII.Carnot.Quotient
public import QINilpotent.PaperII.Differentiation.Tangent

/-! Projection commutes with the rescalings at each point. Therefore
a Pansu limit induces a Pansu limit at the corresponding quotient point.
No claim about projecting a null set is needed. -/
@[expose] public section
namespace QINilpotent.PaperII
open Filter Topology NNReal

attribute [local instance] homogeneousQuotient isometric_quotient

variable {G : Type*} [Group G] [MetricSpace G] [IsIsometricSMul G G]
    {D : Dilations G} {N : Subgroup G} [N.Normal] [IsClosed (N : Set G)]
    {B : G ≃ G} {x : G} {A : G →* G} (d : invariant D N) (h : carriesCosets B N)

theorem carriesCosets.rescale_eq (x y : G) {r : ℝ} (hr : 0 < r) :
    rescale d.descend h.quotient x r y = (QuotientGroup.mk (rescale D B x r y) : G ⧸ N) := by
  apply (d.descend.δ r).injective
  rw [d.descend_apply hr,rescale,rescale,MulEquiv.apply_symm_apply,MulEquiv.apply_symm_apply,
    d.descend_apply hr]
  rfl

theorem limitAt.projected (lim : limitAt D B x A) (y : G) :
    Tendsto (fun r => rescale d.descend h.quotient x r y) (𝓝[>] 0) (𝓝 (A y : G ⧸ N)) := by
  refine ((QuotientGroup.continuous_mk.tendsto (A y)).comp (lim y)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (h.rescale_eq d x y hr).symm

include d h in
theorem limitAt.preserves (lim : limitAt D B x A) : N ≤ N.comap A := by
  intro y hy
  have t := lim.projected d h y
  rw [(QuotientGroup.eq_one_iff y).mpr hy] at t
  simp only [rescale_one] at t
  exact (QuotientGroup.eq_one_iff (A y)).mp (tendsto_nhds_unique t tendsto_const_nhds)

theorem limitAt.quotient (lim : limitAt D B x A) :
    limitAt d.descend h.quotient (x : G ⧸ N) (QuotientGroup.map N N A (lim.preserves d h)) := by
  intro z
  obtain ⟨y,rfl⟩ := QuotientGroup.mk_surjective z
  exact lim.projected d h y

theorem limitAt.graded_quotient (lim : limitAt D B x A)
    (gr : ∀ r : ℝ, 0 < r → ∀ u, A (D.δ r u) = D.δ r (A u))
    (r : ℝ) (hr : 0 < r) (u : G ⧸ N) :
    let T := QuotientGroup.map N N A (lim.preserves d h)
    T (d.descend.δ r u) = d.descend.δ r (T u) := by
  obtain ⟨y,rfl⟩ := QuotientGroup.mk_surjective u
  dsimp only
  rw [d.descend_apply hr,QuotientGroup.map_mk,QuotientGroup.map_mk,d.descend_apply hr,gr r hr]

end QINilpotent.PaperII
