module

public import QINilpotent.PaperI.ExampleContact.Raw
public import QINilpotent.PaperI.ExampleHeis.Maps

/-! The contact atoms are smooth diffeomorphisms, fixing the complement of the strip. -/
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

noncomputable def ε := D.small_change.choose

theorem ε_pos : 0 < D.ε := D.small_change.choose_spec.1
theorem ε_le : D.ε ≤ D.δ/2 := D.small_change.choose_spec.2.1

theorem valid (ht : |t| ≤ D.ε) : |t| < D.δ := D.packet.shrunk (ht.trans D.ε_le)

theorem small_at (ht : |t| ≤ D.ε) (x : ℝ) : Implicit.Small (D.change t x) :=
  D.small_change.choose_spec.2.2 _ ht _

noncomputable def equiv (ht : |t| ≤ D.ε) (x : ℝ) : Heis.H ≃ Heis.H where
  toFun := D.flow t x
  invFun g := Heis.H.coord.symm (Implicit.back (D.change t x) (Heis.H.coord g))
  left_inv g := by dsimp only; rw [D.change_eq,Implicit.back_left (D.small_at ht _),Equiv.symm_apply_apply]
  right_inv g := by
    apply Heis.H.coord.injective
    rw [D.change_eq,Equiv.apply_symm_apply,Implicit.back_right (D.small_at ht _)]

theorem smooth (ht : |t| ≤ D.ε) (x : ℝ) : Heis.Smooth (D.equiv ht x) := by
  change ContDiff ℝ ∞ (fun v => Heis.H.coord (D.flow t x (Heis.H.coord.symm v)))
  simp only [D.change_eq,Equiv.apply_symm_apply]
  exact contDiff_id.add (D.change_smooth (D.valid ht) _)

theorem inverse_smooth (ht : |t| ≤ D.ε) (x : ℝ) : Heis.Smooth (D.equiv ht x).symm :=
  Implicit.back_smooth (D.small_at ht x) (D.change_smooth (D.valid ht) x)

theorem fix (ht : |t| ≤ D.ε) (x : ℝ) (g : Heis.H) (hg : g.y ∉ middle) :
    D.equiv ht x g = g := by
  change g * D.shift t (D.phase x g) = _
  rw [D.still (D.valid ht) hg,mul_one]

theorem stays (ht : |t| ≤ D.ε) (x : ℝ) (g : Heis.H) :
    (D.equiv ht x g).y ∈ middle ↔ g.y ∈ middle := by
  constructor
  · intro hm
    by_contra h
    rw [D.fix ht x _ h] at hm
    exact h hm
  intro hg
  by_contra h
  have he := (D.equiv ht x).injective (D.fix ht x _ h)
  exact h (he.symm ▸ hg)

end Recipe

end QINilpotent.PaperI.Examples.Contact
