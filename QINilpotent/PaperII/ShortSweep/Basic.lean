module

public import QINilpotent.PaperII.ShortAtom.Track

/-! Moving an allowed reading by a finite product of one-parameter groups. The parameter space is a real vector space of finite dimension. -/
@[expose] public section
namespace QINilpotent.PaperII.ShortDirectional
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Variation MatrixGroup NormedSpace
variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ E]
    {B : V → Submodule ℝ E} {x : V} {f : E →L[ℝ] ℝ} {X : V →L[ℝ] V} {Y : E →L[ℝ] E}

def Compatible (B : V → Submodule ℝ E) (X : V →L[ℝ] V) (Y : E →L[ℝ] E) :=
  ∀ (t : ℝ) (x : V) (z : E), z ∈ B x → flow Y t z ∈ B (flow X t x)

def Irreducible (B : V → Submodule ℝ E) :=
  ∀ U : Submodule ℝ V, U ≠ ⊥ →
    (∀ X Y, Compatible B X Y → ∀ u ∈ U, X u ∈ U) → U = ⊤

structure Sweep (B : V → Submodule ℝ E) (x : V) (f : E →L[ℝ] ℝ) where
  S : Type
  [norm : NormedAddCommGroup S]
  [space : NormedSpace ℝ S]
  [finite : FiniteDimensional ℝ S]
  v : S → V
  l : S → (E →L[ℝ] ℝ)
  first : v 0 = x
  reading : l 0 = f
  analytic : AnalyticOnNhd ℝ v univ
  smooth : AnalyticOnNhd ℝ l univ
  allowed : ∀ s z, z ∈ B (v s) → l s z = 0

attribute [instance] Sweep.norm Sweep.space Sweep.finite

namespace Sweep

noncomputable def initial (h : ∀ z ∈ B x, f z = 0) : Sweep B x f where
  S := ℝ
  v := fun _ => x
  l := fun _ => f
  first := rfl
  reading := rfl
  analytic := fun _ _ => analyticAt_const
  smooth := fun _ _ => analyticAt_const
  allowed := fun _ => h

variable (a : Sweep B x f)

noncomputable def extend (c : Compatible B X Y) : Sweep B x f where
  S := a.S × ℝ
  v p := flow X p.2 (a.v p.1)
  l p := (a.l p.1).comp (flow Y (-p.2))
  first := by simp [flow_zero,a.first]
  reading := by
    ext z
    simp [flow_zero,a.reading]
  analytic := by
    intro z _
    have h : AnalyticAt ℝ (fun p : a.S × ℝ => flow X p.2) z :=
      (exp_analytic _).comp (analyticAt_snd.smul analyticAt_const)
    exact ((ContinuousLinearMap.apply ℝ V (E' := V)).analyticAt_bilinear _).comp₂
      ((a.analytic _ (mem_univ _)).comp analyticAt_fst) h
  smooth := by
    intro z _
    have h : AnalyticAt ℝ (fun p : a.S × ℝ => flow Y (-p.2)) z :=
      (exp_analytic _).comp (analyticAt_snd.neg.smul analyticAt_const)
    exact ((ContinuousLinearMap.compL ℝ E E ℝ).analyticAt_bilinear _).comp₂
      ((a.smooth _ (mem_univ _)).comp analyticAt_fst) h
  allowed := by
    rintro ⟨s,t⟩ z m
    apply a.allowed s
    have q := c (-t) _ _ m
    have b := flow_inverse X (-t) (a.v s)
    rw [neg_neg] at b
    simpa only [b] using! q

end Sweep

end QINilpotent.PaperII.ShortDirectional
