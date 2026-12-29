module

public import QINilpotent.PaperI.TraceTime.Ray

/-! The reader has weight at least the critical three-quarter expression. Varying the last letter gives both the intrinsic spatial power and the power along time. -/
@[expose] public section
namespace QINilpotent.PaperI.Traces
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Loops
variable {Ω G L U ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [AddCommGroup U] [Module ℝ U]
    {T : Triple U ℝ} {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {f : Flag.Frame T ι}

namespace Source
variable (E : Source e S f) {B : Submodule ℝ U} {X Y : Submodule ℝ (Dual ℝ U)}
    {r t s : ℝ} {l : Dual ℝ U} {Z : L}
variable [Fintype ι] [IsProbabilityMeasure μ] [FiniteDimensional ℝ U]
    (le : radical T ≤ B) (hZ : Z ∈ derived e E.N) {a : ℝ}
    (ha : (3+E.depth B Z)/4 ≤ a) (hr : a < r) (hr' : r < 1)

include le hZ ha hr hr'
set_option maxHeartbeats 1000000 in
theorem time_reading (i : ι) (y : U) {X : L} (hX : X ∈ E.N) (hm : E.P X ∈ B) :
    RayPower e (costs E.u ((T.T (f.e i)).flip y)) X r ∧
    RayPower e (costs E.u ((T.T (f.e i)).flip y)) Z (r/2) := by
  obtain ⟨J,hJ,rfl⟩ := E.onto y
  let x : Option Bool → L := fun j => j.elim J (fun b => cond b X Z)
  have hx : ∀ j, x j ∈ E.N := by
    rintro (_|(_|_)); exact hJ; exact E.inside hZ; exact hX
  let F := Geometry.Free.model (Option Bool → ℝ) E.positive
  let v := Pi.basisFun ℝ (Option Bool)
  obtain ⟨tr⟩ := E.trial F v x hx
  let : MeasurableSpace F.L := borel F.L
  let : BorelSpace F.L := ⟨rfl⟩
  let : MeasurableSpace F.G := borel F.G
  let : BorelSpace F.G := ⟨rfl⟩
  have : LocallyCompactSpace F.G := F.e.exp.symm.isClosedEmbedding.locallyCompactSpace
  have : SecondCountableTopology F.G := F.e.exp.symm.secondCountableTopology
  let ν : Measure F.G := haar
  have hν := haar_log F.e F.D ν F.H.smooth
  have := haar_right F.e F.D ν F.H.smooth
  have := haar_inv F.e F.D ν F.H.smooth
  have h₀ : 3/4 ≤ a := by linarith [E.depth_nonneg B Z]
  have hp (j : Option Bool) : 0 < Time.scale a j := by
    cases j with
    | none => exact (by linarith : 0 < a)
    | some b => cases b <;> norm_num [Time.scale]
  have b := weighted_letters F.substitution v _ hp
  have hb (j) : E.admissible (x j) (Time.scale a j) := by
    refine ⟨hx _,?_⟩
    rcases j with _|(_|_)
    · exact Or.inl (hr.trans hr').le
    · exact Or.inr ⟨le_rfl,hZ⟩
    exact Or.inl le_rfl
  have full := E.run_full F v x tr b hb
  have measured := E.run_measured F v x tr b hb
  obtain ⟨u,hu,hu'⟩ := exists_between (show 2*a < a+r by linarith)
  have time := E.run_kappa_uniform F v x tr (j := some false) hZ
    (by change 3/2 + E.time Z < u; linarith [E.time_le B Z]) i
  have h₁ := E.mixed_le B Z
  obtain ⟨w,hw,hw'⟩ := exists_between
    (show (1+E.exponent B (mixed T B))/2 < a+r-1 by linarith)
  have hw₀ : 0 ≤ w := by linarith [E.nonneg B (mixed T B)]
  have fresh := (E.run_ray F v x tr (some true)).mpr (E.budget_ray (E.sides le hw).third hw₀
    (third_row T B (f.e i) hm) hX hm)
  have raw (l) := (E.run_ray F v x tr none).mpr (E.raw l _)
  have he := Time.read F.H v tr b full measured i (E.zero Z hZ) time fresh raw hν
    h₀ (hr.trans hr') hr (by linarith) hu' (by linarith)
  have hn : 0 < r := by linarith
  have ht := E.run_high F v x tr b (some false) hn (by change r < 2; linarith) full hν he
  have hs := E.run_high F v x tr b (some true) hn hr' full hν he
  rw [Time.scale,div_one] at hs
  exact ⟨hs,ht⟩

end Source

end QINilpotent.PaperI.Traces
