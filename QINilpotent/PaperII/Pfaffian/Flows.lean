module

public import QINilpotent.PaperII.Pfaffian.Quartic

/-! A scalar bilinear form of infinitesimal weight r scales by exp(tr) on the one-parameter subgroup. -/
@[expose] public section
namespace QINilpotent.PaperII.RankOne
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Koszul Cut LastLowering WallVolume

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {a₀ : V ≃ₗ[ℝ] V} {A B : L →L[ℝ] L} {n j k s : ℕ} {u v : L} {θ t : ℝ}
    {p : Fin s → L} {w : Fin s → ℝ} {N : Submodule ℝ L}
    {U W : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {σ : Action V W} {q : W →ₗ[ℝ] L} {ρ : Rep (fullGroup H.horizontal) W}
    {z : W}
    {C : Chain L n} {m : ℕ} {a₁ a₂ a₃ : U}
    {I : Type*} [Fintype I] {b₁ : OrthonormalBasis I ℝ U}
    {E : Type*} [LieRing E] [LieAlgebra ℝ E] {P : PeriodicModel.Pair ℝ E}
    {a b d₀ : E} {w₀ w₁ w₂ : L} {φ : P.P →ₗ[ℝ] L}
    {x₀ x₁ x₂ x₃ x₄ : L} {C₀ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}

theorem flow_derivative (M : Model H W) (p : X ∈ alg (fullGroup H.horizontal)) (s : ℝ) (u : L) :
    HasDerivAt (fun t => extend H (flow X t) u)
      (M.infinitesimal X (extend H (flow X s) u)) s := by
  let z := M.map.symm u
  have b (t : ℝ) : extend H (flow X t) u = M.map (M.ρ.act (flow X t) z) := by
    have q := M.intertwine ((closed_full H).line p t) (M.map.symm u)
    rwa [M.map.apply_symm_apply] at q
  have l := M.map.toLinearMap.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
    ((M.ρ.flow_derivative (closed_full H) p s).clm_apply (hasDerivAt_const s z))
  rw [map_zero,add_zero] at l
  rw [b]
  change HasDerivAt _ (M.map (M.ρ.d X (M.map.symm (M.map (M.ρ.act (flow X s) z))))) s
  rw [LinearEquiv.symm_apply_apply]
  exact l.congr_of_eventuallyEq (.of_forall b)

theorem scalar_flow {f : ℝ → ℝ} (p : ∀ t, HasDerivAt f (r * f t) t) (s : ℝ) :
    f s = Real.exp (s*r) * f 0 := by
  let l (t) := Real.exp (-(t*r)) * f t
  have h (t) : HasDerivAt l 0 t := by
    have q := ((((hasDerivAt_id' t).mul_const r).neg).exp).mul (p t)
    convert q using 1
    ring
  have g := is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt)
    (fun t => (h t).deriv) s 0
  unfold l at g
  rw [zero_mul,neg_zero,Real.exp_zero,one_mul,Real.exp_neg] at g
  rw [← g,mul_inv_cancel_left₀ (Real.exp_ne_zero _)]

theorem form_flow (M : Model H W) (p : X ∈ alg (fullGroup H.horizontal))
    (B : LinearMap.BilinForm ℝ L)
    (a : ∀ u v, B (M.infinitesimal X u) v + B u (M.infinitesimal X v) = r * B u v)
    (s : ℝ) (u v : L) :
    B (extend H (flow X s) u) (extend H (flow X s) v) = Real.exp (s*r) * B u v := by
  let C : L →ₗ[ℝ] (L →L[ℝ] ℝ) :=
    { toFun := fun x => (B x).toContinuousLinearMap
      map_add' := fun x y => ContinuousLinearMap.ext fun z => by
        change B (x+y) z = B x z + B y z
        rw [map_add,LinearMap.add_apply]
      map_smul' := fun a x => ContinuousLinearMap.ext fun z => by
        change B (a • x) z = a • B x z
        rw [map_smul,LinearMap.smul_apply] }
  let f (t : ℝ) := B (extend H (flow X t) u) (extend H (flow X t) v)
  have w (t : ℝ) : HasDerivAt f (r * f t) t := by
    unfold f
    rw [← a]
    exact (C.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (flow_derivative M p t u)).clm_apply (flow_derivative M p t v)
  simpa only [f,flow_unit,extend_one,one_apply_eq_self] using scalar_flow w s

end QINilpotent.PaperII.RankOne
