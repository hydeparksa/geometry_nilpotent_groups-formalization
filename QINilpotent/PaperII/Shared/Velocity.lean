module

public import QINilpotent.PaperII.Shared.CoordinateBounds
public import Mathlib.Tactic.Module

/-! Differentiate the three-step product in exponential coordinates.
At a fixed time the moving displacement has the form
exp((t-s)v) exp(k) d(s), where d(t) is the identity. -/
@[expose] public section
namespace QINilpotent.PaperII
open Filter Topology NNReal

variable {G L V Z Q H : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {e : ExpChart G L} {D : Dilations G} {P : Horizontal e D V}
    [Group Q] [Group H] [TopologicalSpace H]
    {S : SecondLayer P Q Z} {C : ThirdLayer S H}
    {A : G →* G} {B : G ≃ G} {u : G} {b : ℝ → G} {j : ℕ} {K J : ℝ≥0}

variable [FiniteDimensional ℝ V] {R : Triple V Z} {t : ℝ}

structure Velocity (f : ℝ → Coords V Z) (t : ℝ) (dx : V) (dw : V →L[ℝ] Z) (dz : Z) : Prop where
  p : HasDerivAt (fun s => (f s).1) dx t
  w : HasDerivAt (fun s => (f s).2.1) dw t
  z : HasDerivAt (fun s => (f s).2.2) dz t

namespace Velocity

theorem bilinear {U W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {f g : ℝ → U} {v w : U}
    (A : U →L[ℝ] U →L[ℝ] W) (h : HasDerivAt f v t) (k : HasDerivAt g w t) :
    HasDerivAt (fun s => A (f s) (g s)) (A v (g t) + A (f t) w) t :=
  (A.hasFDerivAt.comp_hasDerivAt t h).clm_apply k

theorem mul {f g : ℝ → Coords V Z} {x y : V} {u w : V →L[ℝ] Z} {z l : Z}
    (hf : Velocity f t x u z) (hg : Velocity g t y w l) (R : Triple V Z) :
    Velocity (fun s => bch R (f s) (g s)) t (x+y)
      (u+w+(1/2 : ℝ) • (cross R x (g t).1 + cross R (f t).1 y))
      (z+l+(1/2 : ℝ) • ((w (f t).1 + (g t).2.1 x) - (u (g t).1 + (f t).2.1 y)) +
        (1/12 : ℝ) • ((cross R x (g t).1 + cross R (f t).1 y) ((f t).1 - (g t).1) +
          cross R (f t).1 (g t).1 (x-y))) := by
  have bracket := bilinear (W := V →L[ℝ] Z) (cross R) hf.p hg.p
  have term := (hg.w.clm_apply hf.p).fun_sub (hf.w.clm_apply hg.p)
  exact ⟨hf.p.fun_add hg.p,(hf.w.fun_add hg.w).fun_add (bracket.const_smul (1/2 : ℝ)),
    ((hf.z.fun_add hg.z).fun_add (term.const_smul (1/2 : ℝ))).add
      ((bracket.clm_apply (hf.p.fun_sub hg.p)).const_smul (1/12 : ℝ))⟩

theorem left {v : V} (k : Coords V Z) (R : Triple V Z) (t : ℝ) :
    Velocity (fun s : ℝ => bch R ((t-s) • v,0,0) k) t (-v)
      ((1/2 : ℝ) • cross R k.1 v)
      (-(1/2 : ℝ) • k.2.1 v - (1/12 : ℝ) • cross R k.1 v k.1) := by
  have h : Velocity (fun s : ℝ => ((t-s) • v,(0 : V →L[ℝ] Z),(0 : Z))) t (-v) 0 0 :=
    ⟨by simpa using (((hasDerivAt_id' t).const_sub t).smul_const v),
      hasDerivAt_const _ _,hasDerivAt_const _ _⟩
  have hk : Velocity (fun _ => k) t 0 0 0 :=
    ⟨hasDerivAt_const _ _,hasDerivAt_const _ _,hasDerivAt_const _ _⟩
  have skew : cross R v k.1 = -cross R k.1 v := by
    ext a
    exact R.skew a _ _
  have comb := h.mul hk R
  simp [skew] at comb
  simpa only [one_div,neg_smul,sub_eq_add_neg,smul_neg] using comb

theorem move {d : ℝ → Coords V Z} {y : V} (hd : Velocity d t y 0 0) (zero : d t = 0)
    (k : Coords V Z) (R : Triple V Z) (v : V) :
    Velocity (fun s => bch R (bch R ((t-s) • v,0,0) k) (d s)) t (y-v)
      (-cross R v k.1 + (1/2 : ℝ) • cross R k.1 (y-v))
      (-k.2.1 v - (1/2 : ℝ) • k.2.1 (y-v) + (1/12 : ℝ) • cross R k.1 (y-v) k.1) := by
  have comb := (left (v := v) k R t).mul hd R
  have skew : cross R v k.1 = -cross R k.1 v := by
    ext a
    exact R.skew a _ _
  have base : bch R ((t-t) • v,0,0) k = k := by simp [bch]
  rw [zero,base] at comb
  simp only [Prod.fst_zero,Prod.snd_zero,map_zero,zero_add,add_zero,sub_zero,
    neg_smul] at comb
  refine ⟨?_,?_,?_⟩
  · rw [sub_eq_neg_add]; exact comb.p
  · convert comb.w using 1
    rw [skew,map_sub]
    module
  · convert comb.z using 1
    simp [map_sub]
    module

end Velocity
end QINilpotent.PaperII
