module

public import QINilpotent.PaperII.Carnot.Projection

/-! The projection to weight one is a homomorphism, and in
exponential coordinates it is a linear retraction of the inclusion. -/
@[expose] public section
namespace QINilpotent.PaperII.Stratified

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)

noncomputable def first : L →ₗ[ℝ] V :=
  (LinearEquiv.ofInjective i H.injective).symm.toLinearMap.comp
    ((H.layer 0).codRestrict i.range (by simpa only [stratum] using H.layer_mem 0))

theorem incl_first (x : L) : i (H.first x) = H.layer 0 x := by
  let A := LinearEquiv.ofInjective i H.injective
  have hx : H.layer 0 x ∈ i.range := by simpa only [stratum] using H.layer_mem 0 x
  exact congrArg Subtype.val (A.apply_symm_apply ⟨_,hx⟩)

theorem first_incl (v : V) : H.first (i v) = v :=
  H.injective ((H.incl_first _).trans (H.layer_eq (mem_first_stratum _ _ v)))

theorem first_scale {r : ℝ} (hr : 0 < r) (x : L) :
    H.first (D.linear e r x) = r • H.first x := by
  apply H.injective
  rw [H.incl_first,H.layer_scale _ hr,map_smul i,H.incl_first,pow_one]

theorem first_ad (x y : L) : H.first (e.ad x y) = 0 := by
  apply H.injective
  rw [H.incl_first,H.layer_ad_zero,map_zero]

variable [FiniteDimensional ℝ L]

theorem first_product (x y : L) : H.first (e.product (x,y)) = H.first x + H.first y := by
  apply H.injective
  rw [H.incl_first,H.layer_product_zero,map_add,H.incl_first,H.incl_first]

omit [IsTopologicalGroup G] [FiniteDimensional ℝ L] in
theorem log_scale {r : ℝ} (hr : 0 < r) (g : G) :
    e.exp.symm (D.δ r g) = D.linear e r (e.exp.symm g) := by
  apply e.exp.injective
  rw [D.linear_exp e hr,e.exp.apply_symm_apply,e.exp.apply_symm_apply]

noncomputable def horizontal : Horizontal e D V where
  incl := i
  p x := H.first (e.exp.symm x)
  proj v := by rw [e.exp.symm_apply_apply,H.first_incl]
  add x y := by
    simpa only [ExpChart.product,e.exp.apply_symm_apply] using
      H.first_product (e.exp.symm x) (e.exp.symm y)
  cont := H.first.continuous_of_finiteDimensional.comp e.exp.symm.continuous
  dilate := H.scale
  scale := by
    intro r hr x
    rw [log_scale hr,H.first_scale hr]

theorem horizontal_exp (x : L) : H.horizontal.p (e.exp x) = H.first x := by
  change H.first (e.exp.symm (e.exp x)) = _
  rw [e.exp.symm_apply_apply]

end QINilpotent.PaperII.Stratified
