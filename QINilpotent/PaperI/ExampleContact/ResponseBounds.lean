module

public import QINilpotent.PaperI.ExampleContact.Response

/-! The two endpoint matrices are smooth packets. Interpolating between them gives a common bound for every scale. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Contact
open Module Set Filter Topology
open scoped ContDiff
open Heis (Plane V area)
open Real Metric
open scoped NNReal

theorem prod_smooth {A E F G : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {a : A} {f : A → E →L[ℝ] F} {g : A → E →L[ℝ] G}
    (hf : ContDiffAt ℝ ∞ f a) (hg : ContDiffAt ℝ ∞ g a) :
    ContDiffAt ℝ ∞ (fun x => (f x).prod (g x)) a :=
  (ContinuousLinearMap.prodL (𝕜 := ℝ) (E := E) (F := F) (G := G) ℝ).contDiff.contDiffAt.comp _
    (hf.prodMk hg)

open Paths
namespace Recipe
variable (D : Recipe) {t : ℝ} {p : Plane}
variable {a : ℝ → Heis.H} {s : ℝ} {v : V}

theorem response_packet (z : ℝ) : Packet D.δ (fun t => D.response t z) := by
  refine ⟨D.pos,?_,?_,?_⟩
  · intro t ht p
    have d := D.packet.diff.smooth t ht p
    have l := D.smooth_loc ht p
    have u := D.first.smooth.contDiffAt.comp _ l
    have h : ContDiffAt ℝ ∞ (fun w : ℝ × Plane => D.ray z w.2) (t,p) := by
      unfold ray b
      apply prod_smooth <;> fun_prop
    have r : ContDiffAt ℝ ∞ (fun w : ℝ × Plane => (D.β*D.U (D.location w.1 w.2)) • centre)
        (t,p) := (contDiffAt_const.mul u).smul contDiffAt_const
    exact prod_smooth (d.clm_comp h) r
  · intro t ht x y
    simp [response,ray,location,D.period,D.first.period x _,D.packet.diff.period t ht x y]
  intro t ht p hp
  apply ContinuousLinearMap.ext
  intro v
  simp [D.response_apply,D.packet.diff.flat t ht p hp,location,D.edge ht hp,D.first.flat p hp]

theorem interpolate (t z : ℝ) (p : Plane) :
    D.response t z p = (1-z) • D.response t 0 p + z • D.response t 1 p := by
  have he (v : V) : D.ray z p v = (1-z) • D.ray 0 p v + z • D.ray 1 p v := by
    ext <;> simp [ray_apply] <;> ring
  apply ContinuousLinearMap.ext
  intro v
  ext <;> simp [response_apply,he v]; ring

theorem response_bound :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ t, |t| ≤ D.ε → ∀ z ∈ Icc (0:ℝ) 1, ∀ p, ‖D.response t z p‖ ≤ B := by
  obtain ⟨B,hB,k⟩ := (D.response_packet 0).bounded
  obtain ⟨C,hC,l⟩ := (D.response_packet 1).bounded
  refine ⟨B+C,by linarith,fun t ht z hz p => ?_⟩
  rw [interpolate]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr hz.2)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ hz.1)).trans
      (k _ (ht.trans D.ε_le) p)
  rw [norm_smul,Real.norm_of_nonneg hz.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) hz.2).trans (l _ (ht.trans D.ε_le) p)

end Recipe

end QINilpotent.PaperI.Examples.Contact
