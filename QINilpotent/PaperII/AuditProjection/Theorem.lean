module

public import QINilpotent.PaperII.AuditProjection.Lifting

/-! The lower central series is the exponential of the weight filtration. The first projection is the full abelianisation, without taking a topological closure. -/
@[expose] public section
namespace QINilpotent.PaperII.Audit
open scoped commutatorElement

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c n : ℕ}
    (H : Stratified e D i c) [FiniteDimensional ℝ L]
include H

theorem lower_central (n : ℕ) :
    e.matches ((⊤ : Subgroup G).lowerCentralSeries n) (filtration e i n) := by
  induction n with
  | zero => intro z; rw [Subgroup.lowerCentralSeries_zero,H.start]; simp
  | succ n ih =>
    rw [Subgroup.lowerCentralSeries_succ,Subgroup.commutator_comm]
    let S := ⁅(⊤ : Subgroup G),(⊤ : Subgroup G).lowerCentralSeries n⁆
    intro z
    constructor
    · let h := (filtered_ideal H (n+1)).closedUnder
      suffices a : S ≤ H.central.subgroup h by
        exact fun t => (H.central.exp_mem h z).mp (a t)
      apply Subgroup.commutator_le.mpr
      intro g _ u hu
      obtain ⟨x,rfl⟩ := e.exp.surjective g
      obtain ⟨y,rfl⟩ := e.exp.surjective u
      exact raises H x ((ih y).mp hu)
    · suffices a : ∀ t m : ℕ, n ≤ m → c ≤ m+1+t →
          ∀ z ∈ filtration e i (m+1), e.exp z ∈ S from a c n le_rfl (by omega) z
      intro t
      induction t with
      | zero =>
        intro m _ ge z hz
        have b : z ∈ filtration e i c := filtration_antitone ge hz
        rw [H.last,Submodule.mem_bot] at b
        rw [b,e.zero]
        exact S.one_mem
      | succ t ht =>
        intro m le ge z hz
        apply lift_layer H (ht (m+1) (by omega) (by omega)) _ hz
        intro x y hy
        exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _)
          ((ih y).mpr (filtration_antitone le hy))

theorem abelianisation (g : G) : H.horizontal.p g = 0 ↔ g ∈ commutator G := by
  have t := (lower_central H 1).log g
  rw [Subgroup.lowerCentralSeries_succ,Subgroup.lowerCentralSeries_zero,← commutator_def] at t
  rw [← t]
  change H.first (e.exp.symm g) = 0 ↔ _
  rw [← H.injective.eq_iff,H.incl_first,map_zero]
  constructor
  · intro a
    simpa only [a,sub_zero] using H.tail_mem (H.base (e.exp.symm g))
  · exact fun h => H.layer_vanish h (by decide)

theorem same_projection (g u : G) :
    H.horizontal.p g = H.horizontal.p u ↔ (g : G ⧸ commutator G) = u := by
  rw [QuotientGroup.eq,← abelianisation H,H.horizontal.add]
  have z : H.horizontal.p (g⁻¹) + H.horizontal.p g = 0 := by
    rw [← H.horizontal.add,inv_mul_cancel,abelianisation H]
    exact Subgroup.one_mem _
  rw [eq_neg_of_add_eq_zero_left z,neg_add_eq_zero]

theorem surjective_projection : Function.Surjective H.horizontal.p :=
  fun v => ⟨e.exp (i v),H.horizontal.proj v⟩

end QINilpotent.PaperII.Audit
