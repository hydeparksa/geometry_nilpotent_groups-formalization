module

public import QINilpotent.PaperII.MatrixGroup.Transverse

/-! Local products from sums of tangent spaces. The summands may
intersect. A linear section of the sum suffices for the inverse function theorem. -/
@[expose] public section
namespace QINilpotent.PaperII.MatrixGroup
open Module Filter Topology Set Metric Variation Adapted
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)} {P Q R : (V →L[ℝ] V) → Prop}

/-- Witness derivatives with arbitrary range in the given subspace. -/
def Param (T : Submodule ℝ (V →L[ℝ] V)) (P : (V →L[ℝ] V) → Prop) : Prop :=
  ∀ d : (V →L[ℝ] V) →L[ℝ] (V →L[ℝ] V), (∀ X, d X ∈ T) →
    ∃ f : (V →L[ℝ] V) → V →L[ℝ] V, f 0 = 1 ∧ HasStrictFDerivAt f d 0 ∧
      ∀ᶠ X in 𝓝 0, P (f X)

theorem parametrise (p : ∀ᶠ X in 𝓝 (0 : V →L[ℝ] V), X ∈ T → P (NormedSpace.exp X)) :
    Param T P := by
  intro d hd
  refine ⟨fun X => NormedSpace.exp (d X),by simp only [map_zero,NormedSpace.exp_zero],?_,?_⟩
  · have h : HasStrictFDerivAt NormedSpace.exp
        (ContinuousLinearEquiv.refl ℝ (V →L[ℝ] V) :
          (V →L[ℝ] V) →L[ℝ] (V →L[ℝ] V)) (d 0) := by
      rw [map_zero]
      exact exp_strict
    exact h.comp 0 d.hasStrictFDerivAt
  · have t := d.continuous.tendsto 0
    rw [map_zero] at t
    filter_upwards [t.eventually p] with x hx using hx (hd x)

theorem param_exp (p : ∀ X ∈ T, P (NormedSpace.exp X)) : Param T P :=
  parametrise (.of_forall p)

theorem split_sum (d : (V →L[ℝ] V) →L[ℝ] (V →L[ℝ] V)) (hd : ∀ X, d X ∈ T ⊔ U) :
    ∃ a b : (V →L[ℝ] V) →L[ℝ] (V →L[ℝ] V), (∀ X, a X ∈ T) ∧ (∀ X, b X ∈ U) ∧ a+b = d := by
  let m := T.subtype.coprod U.subtype
  have hr : ∀ X, d X ∈ LinearMap.range m := by
    simpa only [m,LinearMap.range_coprod,Submodule.range_subtype] using hd
  obtain ⟨f,h⟩ := projective_lifting_property m.rangeRestrict
    (d.toLinearMap.codRestrict _ hr) (LinearMap.range_eq_top.mp m.range_rangeRestrict)
  let a := T.subtype.comp ((LinearMap.fst ℝ T U).comp f)
  let b := U.subtype.comp ((LinearMap.snd ℝ T U).comp f)
  refine ⟨a.toContinuousLinearMap,b.toContinuousLinearMap,fun X => (f X).1.property,
    fun X => (f X).2.property,ContinuousLinearMap.ext fun X => ?_⟩
  exact congrArg Subtype.val (DFunLike.congr_fun h X)

theorem Param.product (p : Param T P) (q : Param U Q)
    (r : ∀ A B, P A → Q B → R (A*B)) : Param (T ⊔ U) R := by
  intro d hd
  obtain ⟨a,b,ha,hb,rfl⟩ := split_sum d hd
  obtain ⟨f,hf,df,mf⟩ := p a ha
  obtain ⟨g,hg,dg,mg⟩ := q b hb
  refine ⟨f*g,by rw [Pi.mul_apply,hf,hg,one_mul],?_,?_⟩
  · apply (df.mul' dg).congr_fderiv
    rw [hf,hg]
    apply ContinuousLinearMap.ext
    intro x
    change 1 * b x + a x * 1 = a x + b x
    rw [one_mul,mul_one,add_comm]
  · filter_upwards [mf,mg] with x hx hy using r _ _ hx hy

theorem Param.near_one (p : Param (⊤ : Submodule ℝ (V →L[ℝ] V)) P) :
    ∀ᶠ A in 𝓝 1, P A := by
  let e := ContinuousLinearEquiv.refl ℝ (V →L[ℝ] V)
  obtain ⟨f,hf,df,mf⟩ := p (e : (V →L[ℝ] V) →L[ℝ] (V →L[ℝ] V)) (fun _ => Submodule.mem_top)
  rw [← hf,← df.map_nhds_eq_of_equiv]
  exact mf

theorem ClosedGroup.local_chart (hg : ClosedGroup G) (p : Param (alg G) P)
    (m : ∀ A, P A → A ∈ operators G) : ∀ᶠ A in 𝓝 1, A ∈ operators G → P A := by
  obtain ⟨T,ht⟩ := (alg G).exists_isCompl
  let Q (A : V →L[ℝ] V) := A ∈ operators G → A = 1
  have t : Param T Q := by
    apply parametrise
    filter_upwards [hg.transverse ht.symm.disjoint] with X hX
    intro hx h
    rw [hX hx h,NormedSpace.exp_zero]
  apply Param.near_one
  rw [← ht.sup_eq_top]
  apply p.product t
  intro A B h k a
  rwa [k (cancel_left (m A h) a),mul_one]

theorem ClosedGroup.near_exp (hg : ClosedGroup G) :
    ∀ᶠ A in 𝓝 1, A ∈ operators G → ∃ X ∈ alg G, NormedSpace.exp X = A :=
  hg.local_chart (param_exp fun X hX => ⟨X,hX,rfl⟩) (by
    rintro _ ⟨X,hX,rfl⟩
    exact hg.exp_mem hX)

end QINilpotent.PaperII.MatrixGroup
