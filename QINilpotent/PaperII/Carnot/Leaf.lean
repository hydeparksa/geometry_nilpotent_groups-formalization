module

public import QINilpotent.Common.Subchart
public import QINilpotent.PaperII.Carnot.Scaling
public import QINilpotent.PaperII.Carnot.StratumMap
public import QINilpotent.PaperII.Weak.Liouville

/-! The leaf of a horizontal subspace, with its restricted metric,
is stratified. Its projection and triple agree with the ambient ones
after the natural inclusions. -/
@[expose] public section
namespace QINilpotent.PaperII.Stratified

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

noncomputable def leafIncl (e : ExpChart G L) (i : V →ₗ[ℝ] L) (E : Submodule ℝ V) :
    E →ₗ[ℝ] leafSpace e i E :=
  (i.comp E.subtype).codRestrict _ (fun v =>
    mem_algebraSpan (mem_first_stratum e (i.comp E.subtype) v))

variable [FiniteDimensional ℝ L]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c) (E : Submodule ℝ V)

noncomputable def leafChart : ExpChart (H.horizontal.H E) (leafSpace e i E) :=
  (H.matches_leaf E).restrict H.smooth

theorem leaf_invariant : invariant D (H.horizontal.H E) :=
  H.generates.invariant (H.horizontal.scale_H E)

theorem leaf_stratum (j : ℕ) :
    (stratum (H.leafChart E) (leafIncl e i E) j).map (leafSpace e i E).subtype =
    stratum e (i.comp E.subtype) j :=
  map_stratum (e := H.leafChart E) (d := e) (i := leafIncl e i E) (j := i.comp E.subtype)
    (leafSpace e i E).subtype LinearMap.id Function.surjective_id (fun _ => rfl)
    ((H.matches_leaf E).restrict_ad H.smooth) j

theorem leaf : Stratified (H.leafChart E) (H.leaf_invariant E).restrict (leafIncl e i E) c where
  smooth := (H.matches_leaf E).restrict_smooth H.smooth
  injective := by
    intro x y heq
    exact Subtype.ext (H.injective (congrArg Subtype.val heq))
  scale := by
    intro r hr v
    apply Subtype.ext
    rw [invariant.restrict_apply _ hr]
    exact H.scale hr v.val
  total := by
    apply Submodule.map_injective_of_injective (f := (leafSpace e i E).subtype) Subtype.val_injective
    rw [Submodule.map_iSup,Submodule.map_subtype_top]
    simp only [H.leaf_stratum]
    rfl
  stop := by
    apply Submodule.map_injective_of_injective (f := (leafSpace e i E).subtype) Subtype.val_injective
    rw [H.leaf_stratum,Submodule.map_bot]
    exact bot_unique ((stratum_restrict e i E c).trans H.stop.le)

theorem leaf_lift (v : E) :
    ((H.leaf E).horizontal.lift v).val = H.horizontal.lift v.val := rfl

theorem leaf_tensor (a b d : E) :
    ((H.leaf E).tensor.T a b d).val = H.tensor.T a.val b.val d.val := by
  rw [tensor_eval,tensor_eval]
  unfold leafChart
  rw [ExpChart.matches.restrict_ad,ExpChart.matches.restrict_ad]
  rfl

variable [FiniteDimensional ℝ V]

theorem leaf_projection (x : H.horizontal.H E) :
    (H.leaf E).horizontal.p x = leafProjection H.horizontal E x := by
  let Q := (H.leaf E).horizontal
  let f := fun y : H.horizontal.H E => (Q.p y).val - H.horizontal.p y.val
  have inv (v : E) (y : H.horizontal.H E) : f (y * Q.lift v) = f y := by
    have eq : (Q.lift v).val = H.horizontal.lift v.val := H.leaf_lift E v
    have aux (P : Horizontal e D V) (w : V) : P.p (P.lift w) = w := P.proj w
    have gen : Q.p (Q.lift v) = v := Q.proj v
    simp only [f,Q.add,gen,Submodule.coe_add,Subgroup.coe_mul,eq,H.horizontal.add,aux,
      add_sub_add_right_eq_sub]
  have h := (H.leaf E).generates.constant inv x
  have unit : f 1 = 0 := by simp [f,Q.one,H.horizontal.one]
  exact Subtype.ext (sub_eq_zero.mp (h.trans unit))

end QINilpotent.PaperII.Stratified
