module

public import QINilpotent.PaperI.ThresholdContact.Different
public import QINilpotent.PaperI.ThresholdWalk.Theorem

/-! Horizontal accumulation and the central limit give ordinary convergence to a shear in operator norm. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric


namespace Threshold
namespace Contact
open Cuts Mark Examples.Heis
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {S : Action H E}

noncomputable def shear (l : Dual ℝ Plane) : V →ₗ[ℝ] ℝ :=
  O.q + l.comp O.p

noncomputable def horizontal (q : V →ₗ[ℝ] ℝ) : Plane := (q X,q Y)

theorem shear_apply (l : Dual ℝ Plane) (x : V) : shear l x = x.2 + l x.1 := rfl

theorem on_generators (q : V →ₗ[ℝ] ℝ) (x : V) :
    q x = x.1.1 * q X + x.1.2 * q Y + x.2 * q Z := by
  have he : x = x.1.1 • X + x.1.2 • Y + x.2 • Z := by
    ext <;> simp [X,Y,Z]
  conv_lhs => rw [he,map_add,map_add,map_smul,map_smul,map_smul]
  rfl

theorem assemble_shear {q : ℕ → V →ₗ[ℝ] ℝ} (l : Dual ℝ Plane)
    (xy : Tendsto (fun n => horizontal (q n)) atTop (𝓝 (l (1,0),l (0,1))))
    (z : Tendsto (fun n => q n Z) atTop (𝓝 1)) :
    Tendsto (fun n => (q n).toContinuousLinearMap) atTop
      (𝓝 (shear l).toContinuousLinearMap) := by
  rw [← assemble_linear]
  apply convergence
  intro x
  simp_rw [on_generators _ x]
  have first : shear l X = l (1,0) := by simp [shear_apply,X]
  have second : shear l Y = l (0,1) := by simp [shear_apply,Y]
  have third : shear l Z = 1 := by simp [shear_apply,Z]; exact l.map_zero
  rw [first,second,third]
  have a : Tendsto (fun n => q n X) atTop (𝓝 (l (1,0))) :=
    continuous_fst.continuousAt.tendsto.comp xy
  have b : Tendsto (fun n => q n Y) atTop (𝓝 (l (0,1))) :=
    continuous_snd.continuousAt.tendsto.comp xy
  exact ((a.const_mul _).add (b.const_mul _)).add (z.const_mul _)

def Every (q : ℕ → V →ₗ[ℝ] ℝ) :=
  ∀ l : Dual ℝ Plane, ∃ φ : ℕ → ℕ, StrictMono φ ∧
    Tendsto (fun n => (q (φ n)).toContinuousLinearMap) atTop
      (𝓝 (shear l).toContinuousLinearMap)

theorem every_of_walk {q : ℕ → V →ₗ[ℝ] ℝ} {a : ℕ → ℝ} {d : ℕ → Bool × Bool}
    (visits : Walk.Visits a d) {c : ℝ} (hc : c ≠ 0) {b : Plane}
    {J : ℕ → ℕ} (hj : Tendsto J atTop atTop)
    (conv : Tendsto (fun n => horizontal (q (J n)) - c • Walk.walk a d n) atTop (𝓝 b))
    (z : Tendsto (fun n => q n Z) atTop (𝓝 1)) : Every q := by
  intro l
  obtain ⟨φ,hφ,t⟩ := visits.perturb (q := fun n => horizontal (q (J n))) hc conv
    (l (1,0),l (0,1))
  have hs := hj.comp hφ.tendsto_atTop
  have he := assemble_shear (q := q ∘ J ∘ φ) l t (z.comp hs)
  have hc : MapClusterPt ((shear l).toContinuousLinearMap) atTop
      (fun n => (q n).toContinuousLinearMap) := by
    refine mapClusterPt_iff_frequently.mpr fun s h => frequently_atTop.mpr fun N => ?_
    obtain ⟨n,hN,hn⟩ := ((hs.eventually (eventually_ge_atTop N)).and (he.eventually h)).exists
    exact ⟨_,hN,hn⟩
  exact hc.tendsto_subseq

end Contact

end Threshold

end QINilpotent.PaperI
