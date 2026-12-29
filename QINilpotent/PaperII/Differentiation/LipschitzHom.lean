module

public import QINilpotent.PaperII.Differentiation.Uniqueness

/-! A Lipschitz map fixing the identity is a homomorphism if its first
projection is additive. Every Lipschitz homomorphism respects the
horizontal layer, and hence all positive dilations. -/
@[expose] public section
namespace QINilpotent.PaperII.Stratified
open NNReal

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    [FiniteDimensional ℝ L] [LocallyCompactSpace G] [IsIsometricSMul G G]
    {K : ℝ≥0}

theorem mul_of_projection {A : G → G} (ha : LipschitzWith K A) (unit : A 1 = 1)
    (add : ∀ x y, H.horizontal.p (A (x*y)) = H.horizontal.p (A x) + H.horizontal.p (A y))
    (x y : G) : A (x*y) = A x * A y := by
  apply congrFun (H.map_unique (ha.comp (isometry_mul_left x).lipschitzWith)
    ((isometry_mul_left (A x)).lipschitzWith.comp ha) _ _) y
  · simp [unit]
  · intro z
    simp only [Function.comp_apply,H.horizontal.add,add]

theorem hom_lift {A : G →* G} (ha : LipschitzWith K A) :
    ∃ a : V →ₗ[ℝ] V, ∀ v, A (H.horizontal.lift v) = H.horizontal.lift (a v) := by
  let T := e.logHom e A ha.continuous
  let a := H.first.comp (T.toLinearMap.comp i)
  refine ⟨a,fun v => ?_⟩
  let f (t : ℝ) := A (H.horizontal.lift (t • v))
  let g (t : ℝ) := H.horizontal.lift (t • a v)
  have eq (t : ℝ) : H.horizontal.p (f t) = H.horizontal.p (g t) := by
    change H.horizontal.p (A (e.exp (i (t • v)))) = H.horizontal.p (e.exp (i (t • a v)))
    rw [← e.exp_logHom e A ha.continuous,H.horizontal_exp,H.horizontal_exp,H.first_incl,
      map_smul,map_smul,map_smul]
    rfl
  have lip (v : V) : ∃ J, LipschitzWith J (fun t : ℝ => H.horizontal.lift (t • v)) :=
    ⟨_,(H.horizontal.lines ⊤).lip ⟨v,Submodule.mem_top⟩⟩
  obtain ⟨_,l⟩ := lip v
  obtain ⟨_,m⟩ := lip (a v)
  have h := H.curve_quotient (ha.comp l) m eq 1
  apply mul_inv_eq_one.mp
  simpa only [Function.comp_apply,one_smul,zero_smul,Horizontal.lift,map_zero,e.zero,
    map_one,inv_one,mul_one] using! h

omit [LocallyCompactSpace G] [IsIsometricSMul G G] in
theorem hom_graded {A : G →* G} {a : V →ₗ[ℝ] V}
    (lift : ∀ v, A (H.horizontal.lift v) = H.horizontal.lift (a v)) (r : ℝ)
    (hr : 0 < r) (y : G) : A (D.δ r y) = D.δ r (A y) := by
  let q (x : G) := A (D.δ r x) * (D.δ r (A x))⁻¹
  have dil (v : V) : D.δ r (H.horizontal.lift v) = H.horizontal.lift (r • v) := H.scale hr _
  have inv (v : V) (x : G) : q (x * H.horizontal.lift v) = q x := by
    simp only [q,map_mul,dil,lift,map_smul,mul_inv_rev]
    group
  exact mul_inv_eq_one.mp ((H.generates.constant inv y).trans (by simp [q]))

end QINilpotent.PaperII.Stratified
