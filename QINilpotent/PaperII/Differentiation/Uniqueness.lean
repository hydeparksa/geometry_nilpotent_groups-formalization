module

public import QINilpotent.PaperII.Differentiation.Vertical
public import QINilpotent.PaperII.Carnot.Generation
public import QINilpotent.PaperII.Shared.ContactProof
public import QINilpotent.PaperII.Weak.Liouville

/-! Uniqueness of Lipschitz lifts. For two lifts of a curve, take
the right quotient of their left increments. Its logarithmic derivative
vanishes. Translating back shows that the original curves differ by
a constant left translation. -/
@[expose] public section
namespace QINilpotent.PaperII.Stratified
open NNReal

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    [FiniteDimensional ℝ L] [LocallyCompactSpace G] [IsIsometricSMul G G]
    {K J : ℝ≥0}

theorem curve_quotient {f g : ℝ → G} (hf : LipschitzWith K f) (hg : LipschitzWith J g)
    (eq : ∀ t, H.horizontal.p (f t) = H.horizontal.p (g t)) (t : ℝ) :
    f t * (g t)⁻¹ = f 0 * (g 0)⁻¹ := by
  let q (r : ℝ) := e.exp.symm (f r * (g r)⁻¹)
  have hd (s : ℝ) : HasDerivAt q 0 s := by
    let a (r : ℝ) := (f s)⁻¹ * f r
    let b (r : ℝ) := (g s)⁻¹ * g r
    let w (r : ℝ) := a r * (b r)⁻¹
    have unit : w s = 1 := by simp [w,a,b]
    have bound (r : ℝ) : dist (w r) (w s) ≤ ((K+J : ℝ≥0) : ℝ) * dist r s := by
      have ha : dist (a r) 1 = dist (f r) (f s) := by
        rw [← dist_mul_left (f s),show f s * a r = f r from mul_inv_cancel_left _ _,mul_one]
      have hb : dist ((b r)⁻¹) 1 = dist (g r) (g s) := by
        rw [← dist_mul_left (b r),mul_inv_cancel,mul_one,← dist_mul_left (g s),
          show g s * b r = g r from mul_inv_cancel_left _ _,mul_one,dist_comm]
      rw [unit,NNReal.coe_add,add_mul]
      refine (dist_triangle _ (a r) _).trans ?_
      rw [ha,show dist (w r) (a r) = dist ((b r)⁻¹) 1 from
        by simpa only [mul_one] using dist_mul_left (a r) ((b r)⁻¹) 1,hb,add_comm]
      exact add_le_add (hf.dist_le_mul r s) (hg.dist_le_mul r s)
    have flat (r : ℝ) : H.horizontal.p (w r) = 0 := by
      simp only [w,a,b,H.horizontal.add,H.horizontal.inv,eq,add_neg_cancel]
    let m (x : L) := e.product (e.product (e.exp.symm (f s),x),e.exp.symm ((g s)⁻¹))
    have hm : Differentiable ℝ m := by
      have h := H.smooth.differentiable (by simp)
      exact h.comp ((h.comp (differentiable_const _ |>.prodMk differentiable_id)).prodMk
        (differentiable_const _))
    have d := (hm _).hasFDerivAt.comp_hasDerivAt s (H.vertical unit bound flat)
    have id : m ∘ (fun r => e.exp.symm (w r)) = q := by
      funext r
      simp only [m,q,Function.comp_apply,ExpChart.product,e.exp.apply_symm_apply,w,a,b]
      group
    rwa [id,map_zero] at d
  exact e.exp.symm.injective (is_const_of_deriv_eq_zero
    (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0)

theorem map_unique {F A : G → G} (hf : LipschitzWith K F) (ha : LipschitzWith J A)
    (one : F 1 = A 1) (eq : ∀ x, H.horizontal.p (F x) = H.horizontal.p (A x)) : F = A := by
  let q (x : G) := F x * (A x)⁻¹
  have inv (v : V) (x : G) : q (x * H.horizontal.lift v) = q x := by
    obtain ⟨_,lip⟩ := path_lip H.horizontal x v
    simpa only [q,Function.comp_apply,path,one_smul,zero_smul,Horizontal.lift,
      map_zero,e.zero,mul_one] using!
        H.curve_quotient (hf.comp lip) (ha.comp lip) (fun t => eq _) 1
  funext x
  apply mul_inv_eq_one.mp
  exact (H.generates.constant inv x).trans (by simp [q,one])

end QINilpotent.PaperII.Stratified
