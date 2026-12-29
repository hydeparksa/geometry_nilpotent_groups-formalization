module

public import QINilpotent.PaperII.Shared.LineIntegration
public import QINilpotent.PaperII.Shared.AffineLeaf

/-! Paper II §2, red:contact in the translation argument. Write w(g)(a)
for [a,v(g)]. The signs in the corrected coordinate use this order of
the entries in the bracket. -/
@[expose] public section
namespace QINilpotent.PaperII
open MeasureTheory Measure Filter NNReal

variable {G L V Z : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {e : ExpChart G L} {D : Dilations G} {P : Horizontal e D V}
    {E : Submodule ℝ V} {R : Triple V Z}
    {u : G → V} {w : G → V →ₗ[ℝ] Z} {z : G → Z}

def path (P : Horizontal e D V) (x : G) (v : V) (t : ℝ) :=
  x * P.lift (t • v)

def centred (w : G → V →ₗ[ℝ] Z) (a : V) (g : G) := w g a - w 1 a

noncomputable def corrected (P : Horizontal e D V) (u : G → V)
    (w : G → V →ₗ[ℝ] Z) (z : G → Z) (g : G) :=
  z g + (1/2 : ℝ) • w 1 (u g) + w 1 (P.p g)

/-- Only the contact equations through degree three on a single line. -/
def contactAt (R : Triple V Z) (u : G → V) (w : G → V →ₗ[ℝ] Z) (z : G → Z)
    (c : ℝ → G) (v : V) (t : ℝ) : Prop :=
  ∃ d : V, HasDerivAt (u ∘ c) d t ∧
    (∀ a, HasDerivAt (fun s => w (c s) a)
      (-R.T a v (u (c t)) + (1/2 : ℝ) • R.T a (u (c t)) d) t) ∧
    HasDerivAt (z ∘ c)
      (-w (c t) v - (1/2 : ℝ) • w (c t) d + (1/12 : ℝ) • R.T (u (c t)) (u (c t)) d) t

omit [Group G] [MetricSpace G] in
theorem mixed_zero (hu : ∀ x, u x ∈ E)
    (hm : ∀ a ∈ E, ∀ v x, R.T a v (u x) = 0) (a : V) (x y : G) :
    R.T a (u x) (u y) = 0 := by
  have h := R.cyclic a (u x) (u y)
  rw [R.skew (u x), hm _ (hu x), hm _ (hu y), neg_zero, add_zero, add_zero] at h
  exact h

variable [FiniteDimensional ℝ V]

theorem derivative_mem {f : ℝ → V} {d : V} {t : ℝ} (hd : HasDerivAt f d t)
    (h : ∀ s, f s ∈ E) : d ∈ E :=
  E.isClosed_of_finiteDimensional.mem_of_tendsto
    (hasDerivAt_iff_tendsto_slope_zero.mp hd)
    (Eventually.of_forall fun _ => E.smul_mem _ (E.sub_mem (h _) (h _)))

omit [Group G] [MetricSpace G] in
theorem derivative_zero {c : ℝ → G} {d : V} {t : ℝ} (hd : HasDerivAt (u ∘ c) d t)
    (A : V →ₗ[ℝ] Z) (h : ∀ y, A (u y) = 0) : A d = 0 := by
  have diff := A.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hd
  exact diff.unique ((hasDerivAt_const t (0 : Z)).congr_of_eventuallyEq
    (Eventually.of_forall fun s => h (c s)))

omit [Group G] [MetricSpace G] in
theorem contactAt.second {c : ℝ → G} {v a : V} {t : ℝ} (hc : contactAt R u w z c v t)
    (h : ∀ x y, R.T a (u x) (u y) = 0) :
    HasDerivAt (fun s => w (c s) a) (-R.T a v (u (c t))) t := by
  obtain ⟨d,hd,dw,_⟩ := hc
  have hz := derivative_zero hd (R.T a (u (c t))) (h _)
  simpa only [hz,smul_zero,add_zero] using dw a

theorem contactAt.third {x : G} {v : V} {t : ℝ}
    (hc : contactAt R u w z (path P x v) v t)
    (hu : ∀ y, u y ∈ E) (hm : ∀ a ∈ E, ∀ v y, R.T a v (u y) = 0)
    (he : ∀ a ∈ E, ∀ y, w y a = w 1 a) :
    HasDerivAt (corrected P u w z ∘ path P x v) (-centred w v (path P x v t)) t := by
  obtain ⟨d,hd,_,dz⟩ := hc
  have de := derivative_mem hd fun s => hu _
  have hz := hm _ (hu (path P x v t)) d (path P x v t)
  rw [R.skew, neg_eq_zero] at hz
  have dp : HasDerivAt (P.p ∘ path P x v) v t := by
    simpa only [Function.comp_def,path,P.add,Horizontal.lift,P.proj,one_smul] using
      (((hasDerivAt_id' t).smul_const v).const_add (P.p x))
  have du := (w 1).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hd
  have dx := (w 1).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t dp
  have eq := (dz.add (du.const_smul (1/2 : ℝ))).add dx
  change HasDerivAt (corrected P u w z ∘ path P x v)
    (-w (path P x v t) v - (1/2 : ℝ) • w (path P x v t) d +
      (1/12 : ℝ) • R.T (u (path P x v t)) (u (path P x v t)) d +
      (1/2 : ℝ) • w 1 d + w 1 v) t at eq
  rw [he d de, hz, smul_zero, add_zero, sub_add_cancel, ← sub_eq_neg_add] at eq
  simpa only [centred,neg_sub] using eq

end QINilpotent.PaperII
