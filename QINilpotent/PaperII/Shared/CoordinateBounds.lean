module

public import QINilpotent.PaperII.Shared.BCH

/-! Regularity needed for red:contact. Near the identity the coordinate
bounds are direct consequences of dilation. Multiplication in coordinates
then gives local Lipschitz continuity at an arbitrary point. -/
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

open Metric
variable [LocallyCompactSpace G] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem homogeneous_bound {f : G → W} (hc : Continuous f) (zero : f 1 = 0)
    (hs : ∀ r : ℝ, 0 < r → ∀ g, f (D.δ r g) = (r^j) • f g) :
    ∃ C : ℝ≥0, ∀ g : G, ‖f g‖ ≤ (C : ℝ) * (dist g 1)^j := by
  obtain ⟨C,hC⟩ := (compact_ball_one D 1).exists_bound_of_continuousOn hc.continuousOn
  have pos := (norm_nonneg _).trans (hC 1 (mem_closedBall_self zero_le_one))
  refine ⟨⟨C,pos⟩,fun g => ?_⟩
  change ‖f g‖ ≤ C * _
  by_cases hg : g = 1
  · rw [hg,zero,norm_zero]
    positivity
  let r := dist g 1
  have hr : 0 < r := dist_pos.mpr hg
  let y := (D.δ r).symm g
  have id : D.δ r y = g := MulEquiv.apply_symm_apply _ _
  have mem : y ∈ closedBall (1 : G) 1 := by
    rw [mem_closedBall,← mul_le_mul_iff_right₀ hr, ← D.scale hr,id,map_one,mul_one]
  have eq := hs r hr y
  rw [id] at eq
  rw [eq,norm_smul,Real.norm_of_nonneg (by positivity),mul_comm]
  exact mul_le_mul_of_nonneg_right (hC y mem) (by positivity)

variable [FiniteDimensional ℝ V] {R : Triple V Z}

theorem productLaw.at_one (law : productLaw C R) :
    ∃ K : ℝ≥0, ∀ x : G, dist x 1 ≤ 1 → ‖coords C x‖ ≤ (K : ℝ) * dist x 1 := by
  obtain ⟨r,hr⟩ := homogeneous_bound (j := 1) (D := D) P.cont P.one
    (fun s hs x => by rw [pow_one,P.scale hs])
  obtain ⟨s,hs⟩ := homogeneous_bound (j := 2) (D := D)
    (f := fun x => (coords C x).2.1) (coords_cont C).snd.fst (by rw [law.unit]; rfl)
    (fun a ha x => by rw [coords_scale C ha])
  obtain ⟨t,ht⟩ := homogeneous_bound C.cz (show C.z 1 = 0 from
    congrArg (fun x : Coords V Z => x.2.2) law.unit) C.scale₃
  refine ⟨max r (max s t),fun x hx => ?_⟩
  have small {k : ℕ} (hk : 1 ≤ k) : dist x 1 ^ k ≤ dist x 1 := by
    simpa only [pow_one] using pow_le_pow_of_le_one dist_nonneg hx hk
  rw [Prod.norm_def,Prod.norm_def,max_le_iff,max_le_iff]
  exact ⟨(hr x).trans (mul_le_mul (by exact_mod_cast le_max_left r (max s t))
    (small le_rfl) (by positivity) (by positivity)),
    (hs x).trans (mul_le_mul (by exact_mod_cast (le_max_left s t).trans (le_max_right r (max s t))) (small (by decide)) (by positivity) (by positivity)),
    (ht x).trans (mul_le_mul (by exact_mod_cast (le_max_right s t).trans (le_max_right r (max s t))) (small (by decide)) (by positivity) (by positivity))⟩

variable [IsIsometricSMul G G] [IsTopologicalGroup G]

theorem productLaw.local (law : productLaw C R) : LocallyLipschitz (coords C) := by
  obtain ⟨L,bd⟩ := law.at_one
  intro x
  let q (p : G × G) := (coords C p.1,coords C (p.1⁻¹*p.2))
  have cq : Continuous q := ((coords_cont C).comp continuous_fst).prodMk
    ((coords_cont C).comp (continuous_fst.inv.mul continuous_snd))
  obtain ⟨M,U,hU,l⟩ := (bch_smooth R).locallyLipschitz (q (x,x))
  have near : {p : G × G | q p ∈ U ∧ dist (p.1⁻¹*p.2) 1 < 1} ∈ 𝓝 (x,x) := by
    change (q ⁻¹' U ∩ {p : G × G | dist (p.1⁻¹*p.2) 1 < 1}) ∈ 𝓝 (x,x)
    refine inter_mem (show q ⁻¹' U ∈ 𝓝 (x,x) from (cq.tendsto (x,x)) hU) ?_
    have c := ((continuous_fst.inv.mul continuous_snd).dist continuous_const :
      Continuous (fun p : G × G => dist (p.1⁻¹*p.2) 1))
    exact (c.continuousAt.eventually (gt_mem_nhds (by simp)))
  obtain ⟨s,hs,t,ht,hst⟩ := mem_nhds_prod_iff.mp near
  refine ⟨M*L,s ∩ t,inter_mem hs ht,LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_⟩
  have pair (a b : G) (ha : a ∈ s) (hb : b ∈ t) :=
    show q (a,b) ∈ U ∧ dist (a⁻¹*b) 1 < 1 from hst (Set.mk_mem_prod ha hb)
  have st := pair y z hy.1 hz.2
  have eq (a b : G) : bch R (q (a,b)).1 (q (a,b)).2 = coords C b := by
    exact (law a (a⁻¹*b)).symm.trans (by rw [mul_inv_cancel_left])
  have lip := l.dist_le_mul (q (y,y)) (pair y y hy.1 hy.2).1 (q (y,z)) st.1
  rw [eq,eq] at lip
  have dd : dist (q (y,y)) (q (y,z)) = ‖coords C (y⁻¹*z)‖ := by
    simp only [q,Prod.dist_eq,dist_self,inv_mul_cancel,law.unit,dist_zero_left,max_eq_right (norm_nonneg _)]
  have dy : dist (y⁻¹*z) 1 = dist y z := by
    rw [← dist_mul_left y,mul_inv_cancel_left,mul_one,dist_comm]
  rw [dd] at lip
  rw [NNReal.coe_mul,mul_assoc,← dy]
  exact lip.trans (mul_le_mul_of_nonneg_left (bd _ st.2.le) M.coe_nonneg)

end QINilpotent.PaperII
