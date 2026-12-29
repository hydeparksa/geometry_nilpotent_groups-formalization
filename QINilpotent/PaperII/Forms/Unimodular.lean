module

public import QINilpotent.PaperII.Forms.VolumeForm
public import QINilpotent.PaperII.Volume.Dimension

/-! The invariant differential into top degree vanishes. In a
homogeneous basis every bracket replacing two vectors belongs to a
strictly higher layer than either of them. All the vectors of that
layer still occur among the remaining arguments. -/
@[expose] public section
namespace QINilpotent.PaperII.Forms
open Module Filter Topology Weak
open scoped ContDiff

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] {n : ℕ}

theorem duplicate (u : Fin (n+2) → L) (α : Form L (n+1)) {j k : Fin (n+1)}
    (h : j ≤ k) {a : Fin (n+2)} (hj : a ≠ j.castSucc) (hk : a ≠ k.succ) :
    α (Matrix.vecCons (u a) (k.removeNth (j.castSucc.removeNth u))) = 0 := by
  obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hj
  have ne : l ≠ k := fun he => hk (he ▸ Fin.succAbove_castSucc_of_le j k h)
  obtain ⟨m,rfl⟩ := Fin.exists_succAbove_eq ne
  exact α.map_eq_zero_of_eq _ (i := 0) (j := m.succ) (by simp [Fin.removeNth]) (Fin.succ_ne_zero m).symm

variable {G V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    [FiniteDimensional ℝ L]

omit [FiniteDimensional ℝ L] in
include H in
theorem term_zero (u : Basis (Fin (n+2)) ℝ L) (d : Fin (n+2) → ℕ)
    (hu : ∀ a, u a ∈ stratum e i (d a)) (α : Form L (n+1)) {j k : Fin (n+1)} (h : j ≤ k) :
    α (Matrix.vecCons (e.ad (u j.castSucc) (u k.succ))
      (k.removeNth (j.castSucc.removeNth u))) = 0 := by
  let p := d j.castSucc + d k.succ + 1
  let y := e.ad (u j.castSucc) (u k.succ)
  let v := k.removeNth (j.castSucc.removeNth u)
  let T := (simple v).comp α.curryLeft
  have hy : H.layer p y = y := H.layer_eq (H.ad_mem (hu _) (hu _))
  change T y = 0
  rw [← hy,← u.sum_repr y,map_sum,map_sum]
  apply Finset.sum_eq_zero
  intro a _
  rw [map_smul,map_smul]
  by_cases hp : d a = p
  · have hj : a ≠ j.castSucc := by intro he; rw [he] at hp; unfold p at hp; omega
    have hk : a ≠ k.succ := by intro he; rw [he] at hp; unfold p at hp; omega
    rw [H.layer_eq (hp ▸ hu a : u a ∈ stratum e i p),
      show T (u a) = 0 from duplicate u α h hj hk,smul_zero]
  · rw [H.layer_zero hp (hu a),map_zero,smul_zero]

include H in
theorem top_closed (u : Basis (Fin (n+1)) ℝ L) (α : Form L n) : Closed e α := by
  cases n with
  | zero => exact ce_scalar H α
  | succ n =>
    let t : H.Index ≃ Fin (n+2) := Fintype.equivOfCardEq
      ((finrank_eq_card_basis H.adapted).symm.trans (finrank_eq_card_basis u))
    let v := H.adapted.reindex t
    let d (a : Fin (n+2)) := (t.symm a).1.val
    have hv (a : Fin (n+2)) : v a ∈ stratum e i (d a) := by
      rw [show v a = _ from H.adapted.reindex_apply t a]
      exact H.adapted_mem _
    unfold Closed
    rw [top_eq v (ce e α),ce_apply H,terms]
    rw [Finset.sum_eq_zero (s := Finset.univ) ?_,neg_zero,zero_smul]
    intro j _
    apply Finset.sum_eq_zero
    intro k hk
    rw [term_zero H v d hv α (Finset.mem_Ici.mp hk),smul_zero]

include H in
theorem volume_cycle (u : Basis (Fin (n+1)) ℝ L) : Cycle e (simple u) := by
  intro α
  rw [show ce e α = 0 from top_closed H u α,map_zero]

theorem volume_weight (u : Basis (Fin n) ℝ L) :
    chainWeight e D H.dimension (simple u) := by
  intro r hr β
  rw [top_pull u,H.det_dilation hr,map_smul]

theorem dimension_pos (u : Basis (Fin (n+1)) ℝ L) : 0 < H.dimension := by
  rw [← H.dimension_sum]
  let t : H.Index ≃ Fin (n+1) := Fintype.equivOfCardEq
    ((finrank_eq_card_basis H.adapted).symm.trans (finrank_eq_card_basis u))
  have : Nonempty H.Index := ⟨t.symm 0⟩
  exact Finset.sum_pos (fun _ _ => Nat.succ_pos _) Finset.univ_nonempty

theorem interior_weight (u : Basis (Fin (n+1)) ℝ L) (Y : V) :
    formWeight e D (H.dimension - 1) (interior u (i Y)) := by
  intro r hr
  have eq := interior_pull u (i Y) (D.linear e r)
  have he : interior u (r • i Y) = r • interior u (i Y) := map_smul _ _ _
  have s (α : Form L n) : (r • α).compContinuousLinearMap (D.linear e r) =
      r • (α.compContinuousLinearMap (D.linear e r)) := rfl
  rw [H.linear_first hr,he,s,H.det_dilation hr] at eq
  apply smul_right_injective _ hr.ne'
  dsimp only
  rw [eq,smul_smul,← pow_succ',Nat.sub_add_cancel (dimension_pos H u)]

end QINilpotent.PaperII.Forms
