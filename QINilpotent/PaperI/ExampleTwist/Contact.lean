module

public import QINilpotent.PaperI.ExampleTwist.Patch

/-! The inverse twist has opposite angle. The area discrepancy is exactly twice the derivative of the central correction. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Twist
open Module Set Filter Topology
open scoped ContDiff
open Heis (Plane area)
open Real Metric

theorem patch_flip (r : ℝ) (v : Plane) : patch (-r) (f r v) = -patch r v := by
  have he (n : ℕ) : size n (f r v) = size n v := by
    rw [size_eq,size_eq,f,rot_ρ]
  by_cases h : ∃ n, v ∈ band n
  · obtain ⟨n,hn⟩ := h
    have hu : f r v ∈ band n := by change size n (f r v) ∈ Ioo (1:ℝ) 9; rw [he]; exact hn
    rw [on_band hu,on_band hn,piece,piece,he]
    ext <;> simp [κ,θ]; ring
  have h' : ¬∃ n, f r v ∈ band n := by
    rintro ⟨n,hn⟩
    apply h
    refine ⟨n,?_⟩
    change size n v ∈ Ioo (1:ℝ) 9
    rw [← he]
    exact hn
  simp [patch,h,h']

theorem inverse (r : ℝ) (v : Plane) : f (-r) (f r v) = v ∧ k (-r) (f r v) = -k r v := by
  unfold k
  rw [show f (-r) (f r v) = rot (patch (-r) (f r v)).1 (f r v) from rfl,patch_flip]
  exact ⟨rot_rot _ _,rfl⟩

theorem size_scale (n : ℕ) (v : Plane) : (R n)^2 * size n v = ρ v := by
  rw [size_eq,R,← pow_mul,Nat.mul_comm,pow_mul,show (4:ℝ)^2=16 by norm_num,
    mul_div_cancel₀ _ (by positivity)]

variable {x : ℝ → Plane} {t : ℝ} {w : Plane}

theorem exact_form (r : ℝ) (hx : HasDerivAt x w t) :
    ∃ a : ℝ, HasDerivAt (fun s => (patch r (x s)).1) a t ∧
      HasDerivAt (fun s => k r (x s)) (a * ρ (x t) / 2) t := by
  rcases local_formula r (x t) with h|⟨n,_,h⟩
  · have eq := hx.continuousAt.eventually h
    refine ⟨0,(hasDerivAt_const _ _).congr_of_eventuallyEq
      (eq.mono fun s hs => congrArg Prod.fst hs),?_⟩
    rw [zero_mul,zero_div]
    exact (hasDerivAt_const _ _).congr_of_eventuallyEq (eq.mono fun s hs => congrArg Prod.snd hs)
  have eq := hx.continuousAt.eventually h
  have hs : ContDiff ℝ ∞ (size n) := by unfold size ρ; fun_prop
  have hu := ((hs.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hx)
  have ht := ((smooth_θ r).differentiable (by simp) _).hasDerivAt.comp t hu
  have hk := ((deriv_κ r _).comp t hu).const_mul ((R n)^2)
  refine ⟨_,ht.congr_of_eventuallyEq (eq.mono fun s hs => congrArg Prod.fst hs),?_⟩
  refine HasDerivAt.congr_of_eventuallyEq ?_ (eq.mono fun s hs => congrArg Prod.snd hs)
  convert hk using 1
  · rfl
  change _ * ρ (x t) / 2 = (R n)^2 * (size n (x t)*_ / 2 * _)
  rw [← size_scale n]
  ring

theorem contact (r : ℝ) (hx : HasDerivAt x w t) :
    HasDerivAt (fun s => k r (x s))
      ((area (f r (x t)) (fderiv ℝ (f r) (x t) w) - area (x t) w)/2) t := by
  obtain ⟨a,ha,hk⟩ := exact_form r hx
  have hf := ((smooth_f r).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hx
  rw [hf.unique (deriv_rot ha hx),f,rot_area,add_sub_cancel_left]
  exact hk

end QINilpotent.PaperI.Examples.Twist
