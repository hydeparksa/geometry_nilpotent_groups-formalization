module

public import QINilpotent.PaperI.ExampleHeis.Maps

/-! The frame map and its inverse in raw coordinates. Left derivatives have a direct expression in terms of ordinary Fréchet derivatives. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Heis
open Module Set Filter Topology
open scoped ContDiff
open Paths
open scoped NNReal
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

noncomputable def ax : V →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst _ _ _).comp (ContinuousLinearMap.fst _ _ _)

noncomputable def transport (y : ℝ) : V →L[ℝ] V :=
  ContinuousLinearMap.id ℝ _ - y • ((ContinuousLinearMap.inr ℝ Plane ℝ).comp ax)

theorem transport_apply (y : ℝ) (v : V) :
    transport y v = (v.1,v.2-y*v.1.1) := by ext <;> simp [transport,ax]

theorem transport_inv (y : ℝ) (v : V) : transport (-y) (transport y v) = v := by
  simp [transport_apply]

theorem smooth_transport : ContDiff ℝ ∞ transport := by unfold transport; fun_prop

theorem speed_coord {a : ℝ → H} {t : ℝ} {v : V} :
    Speed e a t v ↔ HasDerivAt (fun s => H.coord (a s)) (transport (a t).y v) t := by
  rw [speed_iff,transport_apply]
  exact ⟨fun h => (h.1.prodMk h.2.1).prodMk h.2.2,fun h => ⟨h.fst.fst,h.fst.snd,h.snd⟩⟩

def Field (f : H → E) := ContDiff ℝ ∞ (f ∘ H.coord.symm)

noncomputable def D (f : H → E) (g : H) : V →L[ℝ] E :=
  (fderiv ℝ (f ∘ H.coord.symm) (H.coord g)).comp (transport g.y)

variable {f : H → E}

theorem Field.diff (h : Field f) : Field (D f) := by
  have ht : ContDiff ℝ ∞ (fun v : V => transport v.1.2) :=
    smooth_transport.comp contDiff_fst.snd
  exact (ContDiff.fderiv_right h (m := ∞) (by simp)).clm_comp ht

theorem Field.along (h : Field f) {a : ℝ → H} {t : ℝ} {v : V} (ha : Speed e a t v) :
    HasDerivAt (fun s => f (a s)) (D f (a t) v) t :=
  ((ContDiff.differentiable h (by simp) _).hasFDerivAt.comp_hasDerivAt _ (speed_coord.mp ha))

theorem Field.deriv (h : Field f) (g : H) (v : V) :
    HasDerivAt (fun s : ℝ => f (g * e.exp (s • v))) (D f g v) 0 := by
  simpa only [zero_smul,e.zero,mul_one] using h.along (Speed.line e g v 0)

theorem Field.add {g : H → E} (h : Field f) (k : Field g) : Field (fun x => f x + g x) :=
  ContDiff.add h k

theorem Field.smul (h : Field f) (r : ℝ) : Field (fun x => r • f x) := by
  have hh : ContDiff ℝ ∞ (f ∘ H.coord.symm) := h
  exact (contDiff_const (c := r)).smul hh

end QINilpotent.PaperI.Examples.Heis
