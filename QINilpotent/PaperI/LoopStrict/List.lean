module

public import QINilpotent.PaperI.LoopStrict.Pair

/-! A passive letter of length exponent above three halves reads its marked row on the ordinary spatial letter. -/
@[expose] public section
namespace QINilpotent.PaperI.Loops
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
variable {U ι : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ} [Fintype ι]
variable {Ω G L : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {X Y : L} {S : Action G (Hilbert μ)}
    {R : Potential S T} {A B : Coefficients Ω U}
variable [IsProbabilityMeasure μ] [FiniteDimensional ℝ U]

variable {a s u : ℝ} {f : Flag.Frame T ι}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [IsTopologicalGroup G] [FiniteDimensional ℝ L]
    {j : V →ₗ[ℝ] L} {δ : Dilations G} {n : ℕ} (H : Stratified e δ j n)
    (v : Basis Bool ℝ V)
    {x : Bool → U} {g : Dual ℝ U → G → Hilbert μ}
    (sys : System S e (fun b => j (v b)) x T g)
    (ha : 3/2 ≤ a) (hu : 0 < u) (hu' : u < 1) (hm : 2 < a+u)
    (hs : a*s < u)
    (mt : ∀ l, RayPower e (fun x p => size p (g (reading f l) x)) (j (v false))
      (2*(f.w l:ℝ)/3))
    (ms : ∀ l, RayPower e (fun x p => size p (g (reading f l) x)) (j (v true)) (f.w l:ℝ))
    (r : ∀ l b, RayPower e (fun x p => size p (g l x)) (j (v b)) 1)
    (z : U)
    (ray : RayPower e (fun y p => size p (g ((T.T z).flip (x false)) y)) (j (v false)) s)

include H sys ha hu hu' hm hs mt ms r ray
theorem lower_list (J : Geometry.Substitution H) :
    RayPower e (fun y p => size p (g ((T.T z).flip (x false)) y)) (j (v true)) u := by
  have hp (b : Bool) : 0 < travel a b := by
    cases b; exact (by linarith : 0 < a); exact zero_lt_one
  have l := weighted_letters J v _ hp
  have m : Measured (Transfer.weighted J v (travel a)) sys.R (Coordinates.frame f) (fee f (2*a/3)) := by
    intro i
    refine sys.row_box H v l _ ?_
    rintro (_|_)
    · refine ⟨_,?_,mt i⟩
      change a * _ ≤ _
      unfold fee
      exact le_of_eq (by ring)
    refine ⟨_,?_,ms i⟩
    change 1 * _ ≤ _
    have hn : 0 ≤ (f.w i:ℝ) := Rat.cast_nonneg.mpr (by linarith [(f.bounds i).1])
    unfold fee
    nlinarith
  have hf : Boxes μ (Transfer.weighted J v (travel a)) a sys.R.f := by
    refine sys.box H v l (by linarith) fun f b => ⟨_,?_,r f b⟩
    cases b
    · exact (mul_one _).le
    exact (by linarith : (1:ℝ)*1 ≤ a)
  have he (b : Bool) : travel a b < a+u := by cases b <;> simp [travel] <;> linarith
  have hr (b : Bool) : ∃ q, travel a b*q < a+u-travel a b ∧
      RayPower e (fun y p => size p (g ((T.T z).flip (x b)) y)) (j (v b)) q := by
    cases b
    · exact ⟨_,by simp [travel]; exact hs,ray⟩
    exact ⟨_,by simp [travel]; linarith,r _ _⟩
  have hh := second_list_auto H v sys l m hf (by linarith) z
    (fun i j h => (fee_pair f (by linarith) z i j h).trans_lt (by linarith))
    he hr false true (by simp [travel,hu'])
  simpa only [travel,Bool.cond_false,Bool.cond_true,add_sub_cancel_left,div_one] using hh

end QINilpotent.PaperI.Loops
