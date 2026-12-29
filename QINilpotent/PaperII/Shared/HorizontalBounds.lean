module

public import QINilpotent.PaperII.Shared.Contact
public import Mathlib.Topology.Baire.LocallyCompactRegular

/-! Horizontal integration in red:shift. Separate uniform bounds for
each fixed direction suffice. Baire's theorem supplies a single bound
on a ball, which dilations transport to every scale. -/
@[expose] public section
namespace QINilpotent.PaperII
open Metric NNReal Topology
variable {G Z : Type*} [Group G] [MetricSpace G] [MetricSpace Z]

def controlled (D : Dilations G) (f : G → Z) (n : ℕ) : Set G :=
  {a | ∀ r : ℝ, 0 < r → ∀ x, dist (f (x * D.δ r a)) (f x) ≤ (n : ℝ) * r}

variable {D : Dilations G} {f : G → Z} {a b : G} {m n : ℕ}

theorem controlled_mul (ha : a ∈ controlled D f m) (hb : b ∈ controlled D f n) :
    a * b ∈ controlled D f (n+m) := by
  intro r hr x
  rw [map_mul, ← mul_assoc, Nat.cast_add, add_mul]
  exact (dist_triangle _ _ _).trans (add_le_add (hb r hr (x * D.δ r a)) (ha r hr x))

theorem controlled_inv (ha : a ∈ controlled D f m) : a⁻¹ ∈ controlled D f m := by
  intro r hr x
  simpa [dist_comm] using ha r hr (x * D.δ r a⁻¹)

theorem controlled_cover {S : Set G} (gen : Subgroup.closure S = ⊤)
    (bounds : ∀ a ∈ S, ∃ n, a ∈ controlled D f n) : ⋃ n, controlled D f n = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  rw [Set.mem_iUnion]
  have hx : x ∈ Subgroup.closure S := by rw [gen]; exact Subgroup.mem_top _
  induction hx using Subgroup.closure_induction with
  | mem y hy => exact bounds y hy
  | one => exact ⟨0,fun r _ y => by simp⟩
  | mul _ _ _ _ ih jh =>
    obtain ⟨m,hm⟩ := ih
    obtain ⟨n,hn⟩ := jh
    exact ⟨n+m,controlled_mul hm hn⟩
  | inv _ _ ih =>
    obtain ⟨m,hm⟩ := ih
    exact ⟨m,controlled_inv hm⟩

variable [IsTopologicalGroup G] [IsIsometricSMul G G] [LocallyCompactSpace G]

theorem lip_of_cover (hf : Continuous f) (h : ⋃ n, controlled D f n = Set.univ) :
    ∃ K : ℝ≥0, LipschitzWith K f := by
  have closed (n : ℕ) : IsClosed (controlled D f n) := by
    unfold controlled
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun r => isClosed_iInter fun hr => isClosed_iInter fun x =>
      isClosed_le ((hf.comp (continuous_const.mul (D.continuous hr))).dist continuous_const)
        continuous_const
  obtain ⟨n,y,hy⟩ := nonempty_interior_of_iUnion_of_closed closed h
  obtain ⟨s,hs,inc⟩ := nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hy)
  have bound : closedBall (1 : G) s ⊆ controlled D f (n+n) := by
    intro g hg
    have mem : y*g ∈ closedBall y s := by
      simpa using (show dist (y*g) (y*1) ≤ s by rw [dist_mul_left]; exact hg)
    simpa using controlled_mul (controlled_inv (interior_subset hy)) (inc mem)
  refine ⟨⟨((n+n : ℕ) : ℝ) / s,by positivity⟩,LipschitzWith.of_dist_le_mul fun x z => ?_⟩
  by_cases hx : x = z
  · simp [hx]
  let r := dist x z / s
  have hp := dist_pos.mpr hx
  have hr : 0 < r := div_pos hp hs
  let g := (D.δ r).symm (z⁻¹*x)
  have mem : g ∈ closedBall (1 : G) s := by
    rw [mem_closedBall, ← mul_le_mul_iff_right₀ hr, ← D.scale hr]
    unfold g
    rw [MulEquiv.apply_symm_apply, map_one, ← dist_mul_left z, mul_inv_cancel_left, mul_one]
    exact le_of_eq (div_mul_cancel₀ _ hs.ne').symm
  have b := bound mem r hr z
  change dist (f x) (f z) ≤ ((n+n : ℕ) : ℝ) / s * dist x z
  simpa only [g,r,MulEquiv.apply_symm_apply,mul_inv_cancel_left,div_eq_mul_inv,
    mul_assoc,mul_comm,mul_left_comm] using b

variable {L V W : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {e : ExpChart G L} {P : Horizontal e D V}

def generates (P : Horizontal e D V) : Prop :=
  Subgroup.closure (P.lines ⊤).generators = ⊤

omit [IsIsometricSMul G G] [LocallyCompactSpace G] in
theorem generates.top (h : generates P) : P.H ⊤ = ⊤ := by
  apply top_unique
  exact le_trans (le_of_eq h.symm) (Subgroup.closure _).le_topologicalClosure

theorem horizontal_bound (gen : generates P) {F : G → W} (hf : Continuous F)
    (h : ∀ v, ∃ d : G → W, alongDeriv P F v d ∧ ∃ C : ℝ, ∀ x, ‖d x‖ ≤ C) :
    ∃ K : ℝ≥0, LipschitzWith K F := by
  apply lip_of_cover (D := D) hf
  apply controlled_cover gen
  intro a ha
  obtain ⟨v,_,rfl⟩ := (P.mem_generators ⊤).mp ha
  obtain ⟨d,hd,C,bd⟩ := h v
  obtain ⟨n,hn⟩ := exists_nat_gt C
  refine ⟨n,fun r hr x => ?_⟩
  have m := (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun s _ => (hd x s).differentiableAt)
    (fun s _ => (hd x s).deriv.symm ▸ bd (path P x v s) :
      ∀ s ∈ Set.univ, ‖deriv (fun t => F (path P x v t)) s‖ ≤ C)
    (Set.mem_univ (0 : ℝ)) (Set.mem_univ r)
  have zero : P.lift 0 = 1 := by simp [Horizontal.lift,e.zero]
  have dil : D.δ r (P.lift v) = P.lift (r • v) := P.dilate hr v
  rw [dil,dist_eq_norm]
  simp only [zero_smul,zero,mul_one,sub_zero, Real.norm_of_nonneg hr.le] at m
  exact m.trans (mul_le_mul_of_nonneg_right hn.le hr.le)

end QINilpotent.PaperII
