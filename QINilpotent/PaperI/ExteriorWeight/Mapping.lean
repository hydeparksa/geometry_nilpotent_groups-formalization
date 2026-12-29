module

public import QINilpotent.PaperI.ExteriorCost.Line

/-! The weight and physical image of each iterated bracket. The estimates
on auxiliary lists are applied only after checking both properties. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Exterior
open Cuts Mark Scaling Areas Transfer
variable {G L H W : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [Group H] [MetricSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {e : ExpChart G L} {d : ExpChart H W} {σ : DyadicLaw H}
    {π : H →* G} {X Y : L} {P Q : W} {a b : ℝ}

structure Corresponds (d : ExpChart H W) (σ : DyadicLaw H) (π : H →* G) (e : ExpChart G L)
    (Q : W) (Y : L) (a : ℝ) : Prop where
  phys : ∀ s : ℝ, π (d.exp (s • Q)) = e.exp (s • Y)
  eig : ∀ n : ℕ, σ.linear d n Q = (2^n:ℝ)^a • Q

namespace Corresponds
variable (h : Corresponds d σ π e P X b) (j : Corresponds d σ π e Q Y a)
    (hd : smoothLaw d) (he : smoothLaw e) (hπ : Continuous π)

include j
section
omit [IsTopologicalGroup G] [IsTopologicalGroup H]

theorem log : d.logHom e π hπ Q = Y := by
  apply e.exp.injective
  rw [d.exp_logHom]
  simpa only [one_smul] using j.phys 1

theorem scaled (n : ℕ) (g : H) (s : ℝ) : (π ∘ σ.act n) (g * d.exp (s • Q)) =
    (π ∘ σ.act n) g * e.exp (((2^n:ℝ)^a*s) • Y) := by
  rw [Function.comp_apply,map_mul,map_mul,← σ.linear_exp d,map_smul,j.eig,smul_smul,
    mul_comm s,j.phys]
  rfl

include hπ in
theorem add (h : Corresponds d σ π e P X a) :
    Corresponds d σ π e (P+Q) (X+Y) a := by
  refine ⟨fun s => ?_,fun n => by rw [map_add,h.eig,j.eig,smul_add]⟩
  rw [← d.exp_logHom e π hπ,map_smul,map_add,h.log hπ,j.log hπ]

theorem smul (v : ℝ) : Corresponds d σ π e (v • Q) (v • Y) a := by
  refine ⟨fun s => ?_,fun n => by rw [map_smul,j.eig,smul_comm]⟩
  rw [smul_smul,smul_smul,j.phys]

end
include h hd he hπ

theorem ad : Corresponds d σ π e (d.ad P Q) (e.ad X Y) (b+a) := by
  constructor
  · intro s
    rw [← d.exp_logHom e π hπ,map_smul,ExpChart.logHom_ad hd he,h.log hπ,j.log hπ]
  intro n
  have eq : σ.linear d n (d.ad P Q) = d.ad (σ.linear d n P) (σ.linear d n Q) :=
    ExpChart.logHom_ad hd hd _ _ _ _
  rw [eq,h.eig,j.eig,map_smul d.ad]
  change (2^n:ℝ)^b • d.ad P ((2^n:ℝ)^a • Q) = _
  rw [map_smul,smul_smul,Real.rpow_add (by positivity)]

theorem powers (l : ℕ) :
    Corresponds d σ π e ((d.ad P ^ l) Q) ((e.ad X ^ l) Y) (a+b*l) := by
  induction l with
  | zero => simpa using j
  | succ l ih =>
    rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,Nat.cast_succ,
      show a+b*((l:ℝ)+1)=b+(a+b*l) by ring]
    exact h.ad ih hd he hπ

end Corresponds

end Exterior

end QINilpotent.PaperI
