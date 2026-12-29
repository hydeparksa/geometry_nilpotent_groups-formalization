module

public import QINilpotent.PaperII.Adapted.Irreducibility

/-! Equality at the minimum. The midpoint inequality and the
maximum on the unit interval suffice for the whole polar path. -/
@[expose] public section
namespace QINilpotent.PaperII.Adapted
open Module Filter Topology Set Metric
open scoped RealInnerProductSpace InnerProduct

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a : V ≃ₗ[ℝ] V} {ρ : Action V W} {p : W}

open Variation

def Action.Minimal (ρ : Action V W) (p : W) :=
  ∀ A, Unimodular A → ‖p‖ ≤ ‖ρ.act A p‖

theorem Action.Minimal.norm {A : V →L[ℝ] V} (hm : ρ.Minimal p) (h : Unimodular A)
    (line : ρ.Line p A) : ‖ρ.act A p‖ = ‖p‖ := by
  obtain ⟨a,rfl⟩ := as_operator h.ne
  obtain ⟨c,hc⟩ := line
  apply le_antisymm _ (hm _ h)
  by_cases s : |c| ≤ 1
  · rw [hc,norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) s
  · have u : 1 < |c| := lt_of_not_ge s
    have e := hm _ (inverse_unimodular h)
    rw [inverse_line hc (abs_pos.mp (zero_lt_one.trans u)),norm_smul,Real.norm_eq_abs,abs_inv] at e
    rw [hc,norm_smul,Real.norm_eq_abs]
    exact (le_inv_mul_iff₀ (zero_lt_one.trans u)).mp e

theorem interval_bound {f : ℝ → ℝ} (hf : Continuous f) (hn : ∀ t, 0 ≤ f t)
    (cv : ∀ x y z, x+x = y+z → f x ^ 2 ≤ f y * f z)
    (e : f 1 = f 0) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : f t ≤ f 0 := by
  obtain ⟨x,⟨a,b⟩,m⟩ := isCompact_Icc.exists_isMaxOn ⟨t,ht⟩ hf.continuousOn
  have q : f x ^ 2 ≤ f 0 * f x := by
    by_cases h : x+x ≤ 1
    · exact (cv x 0 (x+x) (by ring)).trans (mul_le_mul_of_nonneg_left
        (m (show x+x ∈ Icc (0 : ℝ) 1 from ⟨add_nonneg a a,h⟩)) (hn _))
    · rw [← e]
      exact (cv x 1 (x+x-1) (by ring)).trans (mul_le_mul_of_nonneg_left
        (m (show x+x-1 ∈ Icc (0 : ℝ) 1 from ⟨by linarith,by linarith⟩)) (hn _))
  exact (m ht).trans (by nlinarith [hn 0])

theorem Action.Minimal.fixes_interval {X : V →L[ℝ] V} (hm : ρ.Minimal p)
    (hx : X† = X) {B : V →L[ℝ] V} (e : flow X 1 = B† * B)
    (hb : Unimodular B) (line : ρ.Line p B)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ρ.act (flow X t) p = p := by
  have u := flow_unimodular hx (show (flow X 1).det = 1 by
    rw [e,gram_det,show |B.det| = 1 from hb,one_pow])
  let f := fun t => ρ.cost p (flow X (t/2))
  have f0 : f 0 = ‖p‖ := by
    unfold f Action.cost
    rw [zero_div,show flow X 0 = 1 from flow_zero X,ρ.one]
  have endpt : f 1 = f 0 := by
    have mid := ρ.midpoint hx p (show (1:ℝ)/2 + 1/2 = 0 + 1 by norm_num)
    rw [show flow X 0 = 1 from flow_zero X,ρ.one,e,ρ.mul,ρ.adj,
      ContinuousLinearMap.adjoint_inner_right,real_inner_self_eq_norm_sq,hm.norm hb line] at mid
    rw [f0]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp mid
  have cf : Continuous f := (ρ.cost_cont p).comp ((flow_cont X).comp (continuous_id.div_const 2))
  have small := interval_bound cf (fun _ => norm_nonneg _)
    (fun x y z a => ρ.convex hx p (show x/2+x/2 = y/2+z/2 by linarith)) endpt ht
  change ‖ρ.act (flow X (t/2)) p‖ ≤ f 0 at small
  rw [f0] at small
  have half := ρ.midpoint hx p (show t/4 + t/4 = 0 + t/2 by ring)
  rw [show flow X 0 = 1 from flow_zero X,ρ.one] at half
  have fix : ρ.act (flow X (t/2)) p = p := by
    apply sub_eq_zero.mp
    rw [← norm_eq_zero,← sq_eq_zero_iff]
    apply le_antisymm _ (sq_nonneg _)
    rw [norm_sub_sq_real,real_inner_comm,← half]
    linarith [pow_le_pow_left₀ (norm_nonneg p) (hm _ (u (t/4))) 2,
      pow_le_pow_left₀ (norm_nonneg _) small 2]
  rw [show t = t/2 + t/2 by ring,flow_add,ρ.mul,fix,fix]

theorem Action.Minimal.fixes {X : V →L[ℝ] V} (hm : ρ.Minimal p)
    (hx : X† = X) {B : V →L[ℝ] V} (e : flow X 1 = B† * B)
    (hb : Unimodular B) (line : ρ.Line p B) (t : ℝ) : ρ.act (flow X t) p = p := by
  have pos (s : ℝ) (hs : 0 ≤ s) : ρ.act (flow X s) p = p := by
    obtain ⟨n,hn⟩ := exists_nat_gt s
    have d := hs.trans_lt hn
    have a := hm.fixes_interval hx e hb line
      (show s/n ∈ Icc (0 : ℝ) 1 from ⟨div_nonneg hs d.le,(div_le_one d).mpr hn.le⟩)
    have b (m : ℕ) : ρ.act (flow X (m * (s/n))) p = p := by
      induction m with
      | zero => rw [Nat.cast_zero,zero_mul,show flow X 0 = 1 from flow_zero X,ρ.one]
      | succ m ih => rw [Nat.cast_succ,add_mul,one_mul,flow_add,ρ.mul,a,ih]
    simpa only [show (n : ℝ) * (s/n) = s by field_simp] using b n
  rcases le_total 0 t with a|a
  · exact pos t a
  · have eq := congrArg (ρ.act (flow X t)) (pos (-t) (neg_nonneg.mpr a))
    rw [← ρ.mul,← flow_add,add_neg_cancel,show flow X 0 = 1 from flow_zero X,ρ.one] at eq
    exact eq.symm

end QINilpotent.PaperII.Adapted
