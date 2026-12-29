module

public import QINilpotent.PaperII.Homology.Coefficients

/-! An orthogonal direct sum of tested representations is tested. -/
@[expose] public section
namespace QINilpotent.PaperII.Homology
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots Orbit Representation Forms Cartan
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {n j : ℕ}
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {σ : Action V W} {q : W →ₗ[ℝ] L}
    {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]

noncomputable def plus (ρ : Rep (fullGroup H.horizontal) W) (τ : Rep (fullGroup H.horizontal) Z) :
    Rep (fullGroup H.horizontal) (WithLp 2 (W × Z)) where
  act A := ((WithLp.linearEquiv 2 ℝ (W × Z)).symm.toLinearMap.comp
      (((ρ.act A).toLinearMap.prodMap (τ.act A).toLinearMap).comp
        (WithLp.linearEquiv 2 ℝ (W × Z)).toLinearMap)).toContinuousLinearMap
  one := by rw [ρ.one,τ.one]; rfl
  mul := fun _ _ a b => by rw [ρ.mul a b,τ.mul a b]; rfl
  smooth := by
    apply smooth_operators
    intro x
    exact (WithLp.linearEquiv 2 ℝ (W × Z)).symm.toLinearMap.toContinuousLinearMap.contDiff.comp
      ((ρ.smooth.clm_apply (contDiff_const (c := x.fst))).prodMk
        (τ.smooth.clm_apply (contDiff_const (c := x.snd))))
  adj A := by
    apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
    intro x y
    change ⟪ρ.act (A†) x.fst,y.fst⟫ + ⟪τ.act (A†) x.snd,y.snd⟫ =
      ⟪x.fst,ρ.act A y.fst⟫ + ⟪x.snd,τ.act A y.snd⟫
    rw [ρ.adj,τ.adj,ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.adjoint_inner_left]

variable {ρ : Rep (fullGroup H.horizontal) W} {τ : Rep (fullGroup H.horizontal) Z}
    {w : W} {z : Z} {ℓ : Dual ℝ W} {f : Dual ℝ Z} {P Q : (L →L[ℝ] L) → ℝ}

theorem Tested.plus (t : Tested H ρ) (s : Tested H τ) : Tested H (plus ρ τ) := by
  intro v g
  let Lp := (WithLp.linearEquiv 2 ℝ (W × Z)).symm.toLinearMap
  let L₁ := Lp.comp (LinearMap.inl ℝ W Z)
  let L₂ := Lp.comp (LinearMap.inr ℝ W Z)
  obtain ⟨P,hP,p⟩ := t v.fst (g.comp L₁)
  obtain ⟨Q,hQ,q⟩ := s v.snd (g.comp L₂)
  refine ⟨_,hP.add hQ,?_⟩
  intro a A m
  rw [Pi.add_apply,p m,q m,LinearMap.comp_apply g L₁,LinearMap.comp_apply g L₂,← map_add]
  apply congrArg g
  change Lp (ρ.act (operator a) v.fst,0) + Lp (0,τ.act (operator a) v.snd) =
    Lp (ρ.act (operator a) v.fst,τ.act (operator a) v.snd)
  rw [← map_add,Prod.mk_add_mk,add_zero,zero_add]

theorem Coefficient.add (p : Coefficient H ρ w ℓ P) (r : Coefficient H τ z f Q) :
    ∃ v g, Coefficient H (plus ρ τ) v g (P + Q) := by
  refine ⟨WithLp.toLp 2 (w,z),(ℓ.coprod f).comp (WithLp.linearEquiv 2 ℝ _).toLinearMap,?_⟩
  intro a A m
  rw [Pi.add_apply,p m,r m]
  rfl

theorem Coefficient.smul (p : Coefficient H ρ w ℓ P) (c : ℝ) :
    Coefficient H ρ w (c • ℓ) (c • P) := by
  intro a A m
  rw [Pi.smul_apply,p m]
  rfl

end QINilpotent.PaperII.Homology
