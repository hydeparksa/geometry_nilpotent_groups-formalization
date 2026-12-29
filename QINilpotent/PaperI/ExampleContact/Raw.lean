module

public import QINilpotent.PaperI.ExampleContact.Frame
public import QINilpotent.PaperI.ExampleImplicit.Inverse

/-! In the original coordinates every small map is the identity plus a uniformly small Lipschitz perturbation. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Contact
open Module Set Filter Topology
open scoped ContDiff
open Heis (Plane V area)
open Real Metric
open scoped NNReal
open Paths
namespace Recipe
variable (D : Recipe) {t : ℝ} {p : Plane}
variable {a : ℝ → Heis.H} {s : ℝ} {v : V}

noncomputable def raw (t : ℝ) (p : Plane) : V :=
  (D.field t p,D.central t p-p.2*(D.field t p).1)

theorem raw_packet : Packet D.δ D.raw := by
  refine ⟨D.pos,?_,?_,?_⟩
  · intro t ht p
    have h := D.packet.smooth t ht p
    exact h.prodMk ((D.central_packet.smooth t ht p).sub (contDiffAt_snd.snd.mul h.fst))
  · intro t ht x y
    simp [raw,D.packet.period t ht x y,D.central_packet.period t ht x y]
  intro t ht p hp
  simp [raw,D.packet.flat _ ht p hp,D.central_packet.flat _ ht p hp]

noncomputable def projection : V →L[ℝ] Plane :=
  ((D.α • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ Plane ℝ)) +
   D.β • ContinuousLinearMap.snd ℝ Plane ℝ).prod
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ Plane ℝ))

noncomputable def change (t x : ℝ) (u : V) := t • D.raw t ((x,0) + D.projection u)

theorem change_eq (t x : ℝ) (g : Heis.H) :
    Heis.H.coord (D.flow t x g) = Heis.H.coord g + D.change t x (Heis.H.coord g) := by
  have he : (x,0) + D.projection (Heis.H.coord g) = D.phase x g := by
    ext <;> simp [projection,phase,Heis.H.coord,add_assoc]
  rw [change,he]
  change ((_,_),_) = _
  ext <;> simp [flow,shift,Heis.H.coord,raw,move]
  change g.z+_ -_ = g.z+ t*(_ -g.y*_)
  ring

theorem change_smooth (ht : |t| < D.δ) (x : ℝ) : ContDiff ℝ ∞ (D.change t x) :=
  by
    have := (D.raw_packet.slice ht).smooth
    unfold change
    fun_prop

theorem small_change :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ D.δ/2 ∧ ∀ t, |t| ≤ ε → ∀ x, Implicit.Small (D.change t x) := by
  obtain ⟨K,hK,k⟩ := D.raw_packet.diff.bounded
  have hk : 0 < K := zero_lt_one.trans_le hK
  let B := K*‖D.projection‖
  have hb : 0 ≤ B := by unfold B; positivity
  refine ⟨min (D.δ/2) (1/(B+1)),lt_min (half_pos D.pos) (by positivity),min_le_left _ _,
    fun t ht x => ?_⟩
  have hh : |t| ≤ D.δ/2 := ht.trans (min_le_left _ _)
  have hl : LipschitzWith ⟨K,hk.le⟩ (D.raw t) := lipschitzWith_of_nnNorm_fderiv_le
    ((D.raw_packet.slice (D.raw_packet.shrunk hh)).smooth.differentiable (by simp))
    fun p => k _ hh p
  have hs : |t| * B < 1 := by
    have ht' := (le_div_iff₀ (by positivity)).mp (ht.trans (min_le_right _ _))
    rcases (abs_nonneg t).eq_or_lt with h|h
    · rw [← h,zero_mul]; norm_num
    linarith
  refine ⟨⟨|t| * B,by positivity⟩,hs,LipschitzWith.of_dist_le_mul fun u v => ?_⟩
  change dist (t • D.raw t _) (t • D.raw t _) ≤ |t| * B * dist u v
  rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg t)
  rw [← dist_eq_norm,show B = K*‖D.projection‖ from rfl,mul_assoc]
  refine (hl.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ hk.le)
  rw [dist_add_left,dist_eq_norm,← map_sub,dist_eq_norm]
  exact D.projection.le_opNorm _

end Recipe

end QINilpotent.PaperI.Examples.Contact
