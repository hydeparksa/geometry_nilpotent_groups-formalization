module

public import QINilpotent.PaperI.ExampleEngel.Law

/-! Paper I §19, first example. The average velocity induces a graded automorphism and its first block has no Lie lift. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Engel
open Module Set Filter Topology
open scoped ContDiff
open Heis (Plane area)

open Geometry Scaling MeasureTheory Measure

noncomputable def velocity (v : L) (u : G → G) : L :=
  deriv (fun s : ℝ => e.exp.symm (u (e.exp (s • v)))) 0

theorem point_velocity (b : Bool) (v : L) :
    velocity v (point b) = scale (sign b) v := by
  simp only [velocity,generator,e.exp.symm_apply_apply,map_smul]
  simpa using ((hasDerivAt_id' (0:ℝ)).smul_const (scale (sign b) v)).deriv

theorem average (v : L) : ∫ u, velocity v u ∂law = scale (1/2) v := by
  rw [law,integral_add_measure ((integrable_dirac (by finiteness)).smul_measure (by finiteness))
    ((integrable_dirac (by finiteness)).smul_measure (by finiteness)),
    integral_smul_measure,integral_smul_measure,integral_dirac,integral_dirac,
    point_velocity,point_velocity,ENNReal.toReal_ofReal (by norm_num),
    ENNReal.toReal_ofReal (by norm_num)]
  ext <;> simp [sign,scale] <;> ring

theorem mixed :
    (∃ K, Paths.Bi e (F Real.pi) K) ∧
    ContDiff ℝ ∞ (fun v => e.exp.symm (F Real.pi (e.exp v))) ∧
    IsProbabilityMeasure law ∧
    (∀ᵐ f ∂law, f ∈ closure (range (rebased (F Real.pi)))) ∧
    (∀ x, MeasurePreserving (fun f => rebased f x) law law) ∧
    (∃ B : Set (G → G), MeasurableSet B ∧ 0 < law B ∧ law B < 1 ∧
      ∀ x : G, ∀ᵐ f ∂law, rebased f x ∈ B ↔ f ∈ B) ∧
    ∃ T : L ≃ₗ[ℝ] L, (∀ v, ∫ u, velocity v u ∂law = T v) ∧
      (∀ i v, T v ∈ series C i ↔ v ∈ series C i) ∧
      (∀ i j v w, v ∈ series C i → w ∈ series C j →
        e.ad (T v) (T w) - T (e.ad v w) ∈ series C (i+j+2)) ∧
      ¬ ∃ U : L →ₗ[ℝ] L, (∀ v w, U (e.ad v w) = e.ad (U v) (U w)) ∧
        ∀ v, U v - T v ∈ series C 1 :=
  ⟨bilipschitz _,smooth_F _,probability,on_hull,invariant,nonergodic,
    graded (1/2) (by norm_num),average,graded_layers _ _,fun i j _ _ => graded_bracket _ _ i j,
    no_lift _ (by norm_num)⟩

end QINilpotent.PaperI.Examples.Engel
