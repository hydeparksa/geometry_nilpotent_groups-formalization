module

public import QINilpotent.PaperI.ExampleLaw.Velocity

/-! We compute the first marking by approximating the frame errors by exact derivatives. The second velocity on horizontal inputs vanishes by contact. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Heis
open Module Set Filter Topology
open Paths Scaling Cuts Mark MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal NNReal

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

namespace Family
variable {T : System μ} (P : Family T)

noncomputable def error (v : V) : Values Plane (Hilbert μ) :=
  push O.p (P.θ v) - simple v.1 (ones μ)

theorem error_ae (v : V) (l : Dual ℝ Plane) :
    ⇑(P.error v l) =ᵐ[μ] fun ω => l ((P.B ω 1 v).1 - v.1) := by
  rw [error,LinearMap.sub_apply,push_apply]
  filter_upwards [Lp.coeFn_sub (P.θ v (l.comp O.p)) (simple v.1 (ones μ) l),
    P.realises v (l.comp O.p),ones_real (μ := μ) v.1 l] with ω hs hp ho
  rw [hs,Pi.sub_apply,hp,ho,map_sub]
  rfl

def Identity : Prop := ∀ v : V, O.p (mean μ (P.θ v)) = O.p v

theorem identity_of_derivatives
    (h : ∀ v l, ∃ d p : ℕ → Hilbert μ, (∀ i, T.S.HasD e v (d i) (p i)) ∧
        Tendsto p atTop (𝓝 (P.error v l))) : P.Identity := by
  intro v
  have hm : mean μ (P.error v) = 0 := by
    apply (evalEquiv ℝ Plane).injective
    apply LinearMap.ext
    intro l
    change l (mean μ _) = l 0
    rw [mean_apply,map_zero]
    obtain ⟨d,p,hd,hp⟩ := h v l
    exact tendsto_nhds_unique (((innerSL ℝ (ones μ)).continuous.tendsto _).comp hp)
      (by simpa only [Function.comp_def,innerSL_apply_apply,fun i => T.stationary.derivative (hd i)]
        using! (tendsto_const_nhds (x := (0:ℝ)) (f := atTop (α := ℕ))))
  rwa [error,map_sub,mean_push,mean_const,sub_eq_zero] at hm

theorem original (h : P.Identity) (v : V) :
    (initial e T.S e P.θ).original O v = P.error v := by
  change push O.p (fluct (P.θ v)) = _
  rw [push_fluct,h]
  rfl

theorem marked (h : P.Identity) : P.F.Marked e T.S P.θ := by
  refine ⟨P.velocity,P.acts,T.strong,T.stationary,P.bounded,rfl,fun v => ⟨v,?_⟩⟩
  have hz : Z ∈ derived e ⊤ := Submodule.subset_span
    ⟨X,Submodule.mem_top,Y,Submodule.mem_top,XY⟩
  have he : v - mean μ (P.θ v) = (v.2 - (mean μ (P.θ v)).2) • Z := by
    have hh : (mean μ (P.θ v)).1 = v.1 := h v
    ext <;> simp [hh,Z]
  rw [he]
  exact (derived e ⊤).smul_mem _ hz

theorem second (v : V) (hv : v.2 = 0) : (initial e T.S e P.θ).B O v = 0 := by
  have h : Realises (push O.q (P.θ v)) (fun _ => (0:ℝ)) := by
    intro l
    rw [push_apply]
    filter_upwards [P.realises v (l.comp O.q)] with ω hw
    rw [hw]
    exact congrArg l (P.contact ω _ _ hv)
  rw [Change.B,LinearMap.comp_apply,LinearMap.comp_apply]
  change O.q (mean μ (P.θ v)) = _
  rw [← mean_push,← h.integral,integral_zero]

end Family


end QINilpotent.PaperI.Examples.Heis
