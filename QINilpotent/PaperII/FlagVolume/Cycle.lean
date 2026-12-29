module

public import QINilpotent.PaperII.FlagVolume.Basis

/-! The volume vector of a graded subalgebra is a cycle of
weight equal to the sum of its basis weights. -/
@[expose] public section
namespace QINilpotent.PaperII.FlagVolume
open Module Filter Topology Set Metric Variation Adapted Forms Homology
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {n j : ℕ}
    {K P Q : Submodule ℝ L} {x y z : L} {α : Form L n} {q : ℕ}

omit [FiniteDimensional ℝ L] in
theorem term (H : Stratified e D i c) (s : Stable e P)
    (u : Basis (Fin (n+2)) ℝ P) (d : Fin (n+2) → ℕ)
    (hu : ∀ a, (u a : L) ∈ stratum e i (d a)) (α : Form L (n+1)) {j k : Fin (n+1)} (h : j ≤ k) :
    let w := P.subtypeL ∘ u
    α (Matrix.vecCons (e.ad (w j.castSucc) (w k.succ))
      (k.removeNth (j.castSucc.removeNth w))) = 0 := by
  intro w
  let p := d j.castSucc + d k.succ + 1
  let y : P := ⟨e.ad (w j.castSucc) (w k.succ),s _ (u _).property _ (u _).property⟩
  let v := k.removeNth (j.castSucc.removeNth w)
  let T := (simple v).comp α.curryLeft
  have hy : H.layer p (P.subtype y) = P.subtype y := H.layer_eq (H.ad_mem (hu _) (hu _))
  change T (P.subtype y) = 0
  rw [← hy,← u.sum_repr y,map_sum,map_sum,map_sum]
  apply Finset.sum_eq_zero
  intro a _
  rw [map_smul,map_smul,map_smul]
  by_cases hp : d a = p
  · have hj : a ≠ j.castSucc := by intro he; rw [he] at hp; unfold p at hp; omega
    have hk : a ≠ k.succ := by intro he; rw [he] at hp; unfold p at hp; omega
    rw [H.layer_eq (hp ▸ hu a : P.subtype (u a) ∈ stratum e i p),
      show T (P.subtype (u a)) = 0 from duplicate w α h hj hk,smul_zero]
  · rw [H.layer_zero hp (show P.subtype (u a) ∈ _ from hu a),map_zero,smul_zero]

theorem cycle (H : Stratified e D i c) (s : Stable e P) (u : Basis (Fin (n+1)) ℝ P)
    (d : Fin (n+1) → ℕ) (hu : ∀ a, (u a : L) ∈ stratum e i (d a)) :
    Cycle e (simple (P.subtypeL ∘ u)) := by
  intro β
  cases n with
  | zero => rw [ce_scalar H,map_zero]
  | succ n =>
    rw [simple_apply,ce_apply H,terms,neg_eq_zero]
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k hk => ?_
    have t := term H s u d hu β (Finset.mem_Ici.mp hk)
    dsimp only at t
    rw [t,smul_zero]

omit [FiniteDimensional ℝ L] in
theorem weight (H : Stratified e D i c) (u : Basis (Fin n) ℝ P)
    (d : Fin n → ℕ) (hu : ∀ a, (u a : L) ∈ stratum e i (d a)) :
    chainWeight e D (∑ a, (d a + 1)) (simple (P.subtypeL ∘ u)) := by
  intro r hr β
  let v := P.subtypeL ∘ u
  rw [simple_apply,simple_apply,ContinuousAlternatingMap.compContinuousLinearMap_apply]
  have eq : D.linear e r ∘ v = fun a => r^(d a+1) • v a :=
    funext fun a => H.weight (hu a) hr
  change β (D.linear e r ∘ v) = _
  rw [eq]
  have b := β.toAlternatingMap.map_smul_univ (fun a => r^(d a+1)) v
  rwa [Finset.prod_pow_eq_pow_sum,smul_eq_mul] at b

end QINilpotent.PaperII.FlagVolume
