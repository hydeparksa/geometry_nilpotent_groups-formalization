module

public import QINilpotent.PaperI.AreaWindow.Fourth
public import QINilpotent.PaperI.TransportPositive.Theorem
public import QINilpotent.PaperI.Minimality.Theorem

/-! The conditional projection is contractive in every moment. We minimise the Hilbert norm on a closed convex moment ball with prescribed projection. -/
@[expose] public section
namespace QINilpotent.PaperI.Transport
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Measure Areas

variable {Ω G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] {S : Action G (Hilbert μ)} {J : Subgroup G} [J.Normal]
    {x y : Hilbert μ}

noncomputable abbrev Q (S : Action G (Hilbert μ)) (J : Subgroup G) [J.Normal] :=
  (Space.fixed S J).P

noncomputable abbrev off (S : Action G (Hilbert μ)) :=
  (Space.fixed S ⊤).perp.P

theorem q_shift (x : Hilbert μ) {g : G} (hg : g ∈ J) :
    Q S J (S.T g x) = Q S J x :=
  ((Space.fixed S J).comm _ _).trans ((Space.fixed S J).mem x _ hg)

theorem shift_q (x : Hilbert μ) {g : G} (hg : g ∈ J) :
    S.T g (Q S J x) = Q S J x := (Space.fixed S J).mem x _ hg

theorem q_comm (J : Subgroup G) [J.Normal] (g : G) (x : Hilbert μ) :
    Q S J (S.T g x) = S.T g (Q S J x) := (Space.fixed S J).comm _ _

theorem q_fixed {x : Hilbert μ} (h : ∀ g ∈ J, S.T g x = x) : Q S J x = x :=
  (Space.fixed S J).eq h

theorem q_convex (J : Subgroup G) [J.Normal] {B : Set (Hilbert μ)}
    (cl : IsClosed B) (cv : Convex ℝ B) (stable : ∀ g ∈ J, ∀ z ∈ B, S.T g z ∈ B)
    (hx : x ∈ B) : Q S J x ∈ B := by
  let K := B ∩ {y | Q S J y = Q S J x}
  have closed : IsClosed K := cl.inter (isClosed_eq (Q S J).continuous continuous_const)
  have convex : Convex ℝ K := by
    refine cv.inter ?_
    intro z hz w hw a b ha hb eq
    change Q S J (a • z + b • w) = _
    rw [map_add,map_smul,map_smul,show Q S J z = Q S J x from hz,
      show Q S J w = Q S J x from hw,← add_smul,eq,one_smul]
  obtain ⟨z,hz,min⟩ := exists_norm_eq_iInf_of_complete_convex
    (show K.Nonempty from ⟨x,hx,rfl⟩) closed.isComplete convex (0 : Hilbert μ)
  have fix (g : G) (hg : g ∈ J) : S.T g z = z := by
    have m : S.T g z ∈ K := ⟨stable g hg z hz.1,(q_shift z hg).trans hz.2⟩
    have a := (norm_eq_iInf_iff_real_inner_le_zero convex hz).mp min _ m
    rw [zero_sub,inner_neg_left,inner_sub_right] at a
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [inner_sub_left,inner_sub_right,inner_sub_right,S.iso,real_inner_comm (S.T g z)]
    have b := real_inner_self_nonneg (x := S.T g z - z)
    rw [inner_sub_left,inner_sub_right,inner_sub_right,S.iso,real_inner_comm (S.T g z)] at b
    linarith [real_inner_comm z (S.T g z)]
  rw [← show Q S J z = Q S J x from hz.2,q_fixed fix]
  exact hz.1

variable [IsProbabilityMeasure μ]

theorem q_bound (P : Spatial S) (J : Subgroup G) [J.Normal] {K : ℝ≥0∞ → ℝ}
    (b : Bound K x) : Bound K (Q S J x) := by
  refine Bound.of_level (fun p hp ht => ?_)
    (fun p hp ht => (Scaling.positive _ _).trans (b.le _ hp ht))
  refine q_convex J level_closed (level_convex (le_trans (by norm_num) hp)) ?_ (b.level hp ht)
  intro g _ z hz
  change eLpNorm (S.T g z) p μ ≤ _
  rw [eLpNorm_congr_ae (P.apply g z),
    eLpNorm_comp_measurePreserving (Lp.memLp z).aestronglyMeasurable (P.mp _)]
  exact hz

theorem q_poly (P : Spatial S) (J : Subgroup G) [J.Normal] (m : PolyMoments μ x) :
    PolyMoments μ (Q S J x) :=
  (q_bound P J (Bound.of_poly m)).poly m.allowance

end QINilpotent.PaperI.Transport
