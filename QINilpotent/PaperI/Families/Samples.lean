module

public import QINilpotent.PaperI.Families.Hull

/-! A finite family of evaluations carries the pointwise exponential chart. -/
@[expose] public section
namespace QINilpotent.PaperI.Families
open Module Set
open Filter Topology
open scoped ContDiff Pointwise

variable {I J G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {c : ℕ}
    (C : CentralFiltration e c)
variable [Fintype I]

include C in
theorem smooth_pi : ContDiff ℝ ∞ (fun z : (I → L) × (I → L) =>
    fun i : I => e.product (z.1 i,z.2 i)) := by
  apply contDiff_pi.mpr
  intro i
  have hh := contDiff_apply ℝ (fun _ : I => L) i (n := ∞)
  exact C.smooth.comp ((hh.comp contDiff_fst).prodMk (hh.comp contDiff_snd))

def chart (I : Type*) [Fintype I] (C : CentralFiltration e c) :
    ExpChart (I → G) (I → L) where
  exp := Homeomorph.piCongrRight (fun _ => e.exp)
  zero := funext fun _ => e.zero
  line x a b := funext fun i => e.line (x i) a b
  smooth := (smooth_pi (I := I) C).differentiable (by simp) _

theorem chart_ad (x y : I → L) : (chart I C).ad x y = bracket e x y := by
  ext i
  let f : (I → G) →* G := {
    toFun := fun g => g i
    map_one' := rfl
    map_mul' := fun _ _ => rfl }
  have hf : Continuous f := continuous_apply _
  have law : ContDiff ℝ ∞ (chart I C).product := smooth_pi C
  have a (v : I → L) : (chart I C).logHom e f hf v = v i := e.exp.symm_apply_apply _
  have h := ExpChart.logHom_ad law C.smooth f hf x y
  simp only [a] at h
  exact h

noncomputable def filtration (I : Type*) [Fintype I] (C : CentralFiltration e c) :
    CentralFiltration (chart I C) c where
  smooth := smooth_pi C
  stage := layer C
  start := by ext; simp [mem_layer,C.start]
  stop := by ext; simp [mem_layer,C.stop,funext_iff]
  nested := fun _ _ h => Submodule.pi_mono (fun _ _ => C.nested h)
  lower := by
    intro x n y hy
    rw [chart_ad]
    exact lower C x hy

end QINilpotent.PaperI.Families
