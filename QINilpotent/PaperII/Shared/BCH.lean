module

public import QINilpotent.PaperII.Shared.ThirdLayer
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-! The three coordinates used for red:contact. The second layer is
recorded as the linear map a ↦ [a,v]. In this notation the cubic term
in BCH is the bracket of x-y with [x,y], divided by twelve. -/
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

variable [FiniteDimensional ℝ V] {R : Triple V Z}

abbrev Coords (V Z : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] :=
  V × (V →L[ℝ] Z) × Z

noncomputable def cross (R : Triple V Z) : V →L[ℝ] V →L[ℝ] V →L[ℝ] Z :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => LinearMap.toContinuousLinearMap
        (LinearMap.toContinuousLinearMap.toLinearMap.comp (R.T.flip x).flip)
    map_add' := by intros; ext; change R.T _ (_ + _) _ = _; simp
    map_smul' := by intros; ext; change R.T _ (_ • _) _ = _; simp }

theorem cross_eval (R : Triple V Z) (x y v : V) :
    cross R x y v = R.T v x y := rfl

theorem cross_self (R : Triple V Z) (x : V) : cross R x x = 0 := by
  ext a
  change R.T a x x = 0
  have h := eq_neg_iff_add_eq_zero.mp (R.skew a x x)
  rw [← two_smul ℝ] at h
  exact (smul_eq_zero.mp h).resolve_left (by norm_num)

noncomputable def bch (R : Triple V Z) (x y : Coords V Z) : Coords V Z :=
  (x.1 + y.1,
   x.2.1 + y.2.1 + (1/2 : ℝ) • cross R x.1 y.1,
   x.2.2 + y.2.2 + (1/2 : ℝ) • (y.2.1 x.1 - x.2.1 y.1) +
     (1/12 : ℝ) • (cross R x.1 y.1) (x.1 - y.1))

theorem bch_smooth (R : Triple V Z) :
    ContDiff ℝ 1 (fun q : Coords V Z × Coords V Z => bch R q.1 q.2) := by
  unfold bch
  fun_prop

noncomputable def coords (C : ThirdLayer S H) (x : G) : Coords V Z :=
  (P.p x, (S.read x).toContinuousLinearMap, C.z x)

def productLaw (C : ThirdLayer S H) (R : Triple V Z) : Prop :=
  ∀ x y, coords C (x*y) = bch R (coords C x) (coords C y)

def secondLaw (S : SecondLayer P Q Z) (R : Triple V Z) : Prop :=
  ∀ x y v, S.read (x*y) v = S.read x v + S.read y v + (1/2 : ℝ) • R.T v (P.p x) (P.p y)

theorem productLaw.second (law : productLaw C R) : secondLaw S R := by
  intro x y v
  exact congrArg (fun c : Coords V Z => c.2.1 v) (law x y)

theorem coords_cont (C : ThirdLayer S H) : Continuous (coords C) :=
  P.cont.prodMk ((continuous_clm_apply.mpr (fun a => S.cont a)).prodMk C.cz)

theorem coords_scale (C : ThirdLayer S H) {r : ℝ} (hr : 0 < r) (x : G) :
    coords C (D.δ r x) =
      (r • (coords C x).1, (r^2) • (coords C x).2.1, (r^3) • (coords C x).2.2) := by
  simp only [coords,P.scale hr,C.scale₂ r hr,C.scale₃ r hr,map_smul]

theorem bch_double (R : Triple V Z) (x : Coords V Z) : bch R x x = (2 : ℝ) • x := by
  simp [bch,cross_self,two_smul]
  rfl

theorem productLaw.axis (law : productLaw C R) (v : V) :
    coords C (P.lift v) = (v,0,0) := by
  have sq : D.δ 2 (P.lift v) = P.lift v * P.lift v := by
    rw [Horizontal.lift,P.dilate (by norm_num),map_smul]
    simpa only [one_add_one_eq_two,one_smul] using e.line (P.incl v) 1 1
  have eq := coords_scale C (by norm_num : (0 : ℝ) < 2) (P.lift v)
  rw [sq,law,bch_double] at eq
  let k := coords C (P.lift v)
  have w : k.2.1 = 0 := by
    by_contra h
    have ne : (2 : ℝ) ≠ 2^2 := by norm_num
    exact ne (smul_left_injective ℝ h (congrArg (fun c : Coords V Z => c.2.1) eq))
  have z : k.2.2 = 0 := by
    by_contra h
    have ne : (2 : ℝ) ≠ 2^3 := by norm_num
    exact ne (smul_left_injective ℝ h (congrArg (fun c : Coords V Z => c.2.2) eq))
  exact Prod.ext (P.proj v) (Prod.ext w z)

theorem productLaw.unit (law : productLaw C R) : coords C 1 = 0 := by
  simpa only [Horizontal.lift,map_zero,e.zero] using! law.axis 0

theorem productLaw.inv (law : productLaw C R) (x : G) : coords C x⁻¹ = -coords C x := by
  have eq := law x x⁻¹
  rw [mul_inv_cancel,law.unit] at eq
  let a := coords C x
  let b := coords C x⁻¹
  have p : b.1 = -a.1 := P.inv x
  have w : b.2.1 = -a.2.1 := by
    have aux : 0 = a.2.1 + b.2.1 + (1/2 : ℝ) • cross R a.1 b.1 :=
      congrArg (fun c : Coords V Z => c.2.1) eq
    rw [p,map_neg,cross_self,neg_zero,smul_zero,add_zero] at aux
    exact eq_neg_of_add_eq_zero_right aux.symm
  have z : b.2.2 = -a.2.2 := by
    have aux : 0 = a.2.2 + b.2.2 + (1/2 : ℝ) • (b.2.1 a.1 - a.2.1 b.1) +
        (1/12 : ℝ) • (cross R a.1 b.1) (a.1 - b.1) :=
      congrArg (fun c : Coords V Z => c.2.2) eq
    simp [p,w,cross_self] at aux
    exact eq_neg_of_add_eq_zero_right aux.symm
  exact Prod.ext p (Prod.ext w z)

end QINilpotent.PaperII
