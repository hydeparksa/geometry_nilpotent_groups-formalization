module

public import QINilpotent.PaperI.PathGrowth.Sewing

/-! Dyadic summation preserves polynomial dependence on the moment exponent. -/
@[expose] public section
namespace QINilpotent.PaperI.Detection
open Module Set
open Mark Scaling Filter Topology MeasureTheory
open scoped ENNReal Pointwise

variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {r : I → ℝ} {a b : ℝ} {f g : I → Ω → ℝ}
variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {x y : I → Ω → E} {z : I → Ω → F}
variable (D : Bisection μ I)

theorem Bisection.sew_scalar (ha : 1 < a)
    (base : WithPower μ (fun _ : {i // D.size i ≤ 2} => 0) 0 (fun i => f i.val))
    (rest : WithPower μ D.size a (D.defect f)) : WithPower μ D.size a f := by
  obtain ⟨K,hK,k⟩ := base.estimate
  obtain ⟨M,hM,m⟩ := rest.estimate
  let d := 1 - 2 * (1/2 : ℝ) ^ a
  have hd : 0 < d := positive_gap ha
  let B := fun p => K p + d⁻¹ * M p
  have hB : Allowance B := hK.add (hM.scale (by positivity))
  have bound : ∀ i R, 1 ≤ R → D.size i ≤ R → HasMoments μ (f i) ∧
      ∀ p : ℝ≥0∞, 2 ≤ p → p ≠ ∞ → lpNorm (f i) p μ ≤ B p * R ^ a := by
    refine D.induction_half ?_ ?_
    · intro i R hR hi hs
      let j : {i // D.size i ≤ 2} := ⟨i,hi.trans hs⟩
      refine ⟨base.all j,fun p hp ht => ?_⟩
      have hk := k j 1 le_rfl zero_le_one p hp ht
      rw [Real.rpow_zero,mul_one] at hk
      have hu : K p ≤ B p := le_add_of_nonneg_right (mul_nonneg (by positivity) (hM.nonneg p))
      exact hk.trans (hu.trans (le_mul_of_one_le_right (hB.nonneg p)
        (Real.one_le_rpow hR (by linarith))))
    · rintro i R hR hi ⟨h₁,k₁⟩ ⟨h₂,k₂⟩
      have h₂' : HasMoments μ (D.after f i) := h₂.shift (D.mp i)
      have he : f i = D.before f i + D.after f i + D.defect f i := by
        ext ω
        simp only [Pi.add_apply,defect]
        abel
      rw [he]
      refine ⟨(h₁.add h₂').add (rest.all i),fun p hp ht => ?_⟩
      have hp' : 1 ≤ p := le_trans (by norm_num) hp
      refine (lpNorm_add_le ((h₁.add h₂') p ht) hp').trans ?_
      refine le_trans (add_le_add (lpNorm_add_le (h₁ p ht) hp') le_rfl) ?_
      have hm : M p ≤ d * B p := by
        dsimp only [B]
        rw [mul_add,mul_inv_cancel_left₀ hd.ne']
        exact le_add_of_nonneg_left (mul_nonneg hd.le (hK.nonneg p))
      exact (add_le_add (add_le_add (k₁ p hp ht)
        ((lp_shift p h₂ (D.mp i)).le.trans (k₂ p hp ht)))
        (m i R (by linarith) hi p hp ht)).trans (half_bound (by linarith) hm)
  exact ⟨fun i => (bound i _ (le_max_left 1 _) (le_max_right _ _)).1,B,hB,
    fun i R hR hi => (bound i R hR hi).2⟩

theorem Bisection.sew (ha : 1 < a) (base : LocalGrowth μ D.size x)
    (rest : Growth μ D.size a (D.defect x)) : Growth μ D.size a x := by
  intro l
  apply D.sew_scalar ha (base l)
  have t := rest l
  simp only [Bisection.defect,Bisection.before,Bisection.after,map_sub,map_add] at t
  exact t

end QINilpotent.PaperI.Detection
