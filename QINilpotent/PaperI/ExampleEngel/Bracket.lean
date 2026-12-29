module

public import QINilpotent.PaperI.ExampleEngel.Chart

/-! The two central brackets of different weights. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Engel
open Module Set Filter Topology
open scoped ContDiff
open Heis (Plane area)

noncomputable def bracket (v w : L) : L :=
  (0,(area v.1.1 w.1.1,area v.1.2 w.1.2 + v.1.1.1*w.2.1 - v.2.1*w.1.1.1))

set_option maxHeartbeats 600000 in
theorem Ad (t : ℝ) (v w : L) : e.Ad (e.exp (t • v)) w =
    w + t • bracket v w + (t^2/2) • bracket v (bracket v w) := by
  apply e.exp.injective
  rw [e.exp_Ad]
  change exp _ * exp _ * (exp _)⁻¹ = exp _
  ext <;> simp [G.mul_def,G.inv_def,G.mul,G.inv,exp,bracket,area] <;> ring

theorem ad (v w : L) : e.ad v w = bracket v w := by
  have der := ExpChart.ad_deriv_apply (e := e) smooth v w
  simp only [Ad] at der
  have hs : HasDerivAt (fun t : ℝ => t^2/2) 0 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).pow 2).div_const 2
  have h := (((hasDerivAt_id' (0:ℝ)).smul_const (bracket v w)).const_add w).add
    (hs.smul_const (bracket v (bracket v w)))
  exact der.unique (by simpa using! h)

theorem XY : e.ad X Y = W := by simp [ad,bracket,X,Y,area,W]
theorem XW : e.ad X W = Z := by simp [ad,bracket,X,W,area,Z]
theorem AB : e.ad A B = Z := by simp [ad,bracket,A,B,area,Z]

noncomputable def second : Submodule ℝ L := LinearMap.ker (LinearMap.fst _ _ _)

noncomputable def third : Submodule ℝ L :=
  second ⊓ LinearMap.ker ((LinearMap.fst _ _ _).comp (LinearMap.snd _ _ _))

theorem mem_second (v : L) : v ∈ second ↔ v.1 = 0 := Iff.rfl
theorem mem_third (v : L) : v ∈ third ↔ v.1 = 0 ∧ v.2.1 = 0 := Iff.rfl

theorem ad_second (v w : L) : e.ad v w ∈ second := by rw [ad]; rfl

theorem ad_third (v : L) {w : L} (h : w ∈ second) : e.ad v w ∈ third := by
  rw [ad,mem_third]
  simp [bracket,(mem_second _).mp h,area]

theorem ad_zero (v : L) {w : L} (h : w ∈ third) : e.ad v w = 0 := by
  rw [ad]
  obtain ⟨h₁,h₂⟩ := (mem_third _).mp h
  simp [bracket,h₁,h₂,area]

end QINilpotent.PaperI.Examples.Engel
