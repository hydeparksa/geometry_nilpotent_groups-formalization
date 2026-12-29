module

public import QINilpotent.PaperI.EstimateEnergy.Interior
public import QINilpotent.PaperI.EstimateEnergy.Low
public import QINilpotent.PaperI.EstimateEnergy.TaylorDecay

/-! The time-letter estimate for fixed generators. First take enough
moments for the averaged term, then enough nested balls to absorb the
outer norm. Both choices precede the choice of the dilation radius. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates.Heat.Energy
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped SchwartzMap
open Operator Scaling Geometry.Free

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Fintype ι] {c : ℕ} (F : Geometry.Free.Model V c) (A : GradedScale F.e)
    [MeasurableSpace F.L] [BorelSpace F.L] (ν : Measure F.L) [IsAddHaarMeasure ν]
    (T : Letters ι) (v : Basis ι ℝ V)

variable (eig : ∀ j r, A.act r (F.i (v j)) = r^T.weight j • F.i (v j))
    {y : ι} (hy : T.clock = some y)

include eig hy in
theorem interior_estimate : ∃ l : ℕ, 0 < l ∧ Interior F A ν T v l := by
  let _ : MeasurableSpace F.G := borel F.G
  let _ : BorelSpace F.G := ⟨rfl⟩
  let C := F.H.central
  let X := fun j => F.i (v j)
  let ρ := ν.map F.e.exp
  have : IsHaarMeasure ρ := haar_exp F.e F.D C.smooth ν
  obtain ⟨η,mass⟩ := reflected_mass C ν F.D
  obtain ⟨l,hl,taylor⟩ := averaged_decay C A ν η
  refine ⟨l,hl,fun b s d m₀ => ?_⟩
  obtain ⟨m₁,N,hN,decay⟩ := taylor (b + (finrank ℝ F.L + 1)) s
  let m := max m₀ m₁
  obtain ⟨E,hE,pair⟩ := average_pair_bound C ν F.D A η b m
  have hx (r : ℝ) (_ : 0 < r) (j) (hj : j ∈ T.space) :
      A.act r (F.i (v j)) = r^T.unit • F.i (v j) := by rw [eig,T.spatial j hj]
  have ht (r : ℝ) (_ : 0 < r) :
      A.act r (F.i (v y)) = r^(T.unit*2) • F.i (v y) := by rw [eig,T.temporal y hy]
  obtain ⟨P,hP,step⟩ := inner_decay A (OrthogonalAction.reflect η) ρ F.H v T.space (X y)
    T.unit_pos hx ht (fun j => ⟨T.weight j,T.positive j,fun r _ => eig j r⟩)
    mass (ρ := 1/4) (σ := 1/2) (by norm_num) (by norm_num) (by norm_num)
    s (l*d) (M := 1) zero_le_one (N := N*E) (by positivity)
  obtain ⟨_,small⟩ := compress A ν (isCompact_closedBall (0 : F.L) 1) b
  have big := (tendsto_pow_atTop hl.ne').eventually small
  refine ⟨m,le_max_left _ _,P,hP,?_⟩
  filter_upwards [decay,step,big] with r hr hs hsmall pos
  obtain ⟨J,_,gain⟩ := hs
  refine ⟨J,?_⟩
  intro W U B hU bound K hK k u houter hrows
  obtain ⟨φ,eq,_⟩ := hsmall (pow_pos pos l) hK.support hK.centred hK.size
  have norm (Z : 𝓢(F.L,ℝ) →L[ℝ] ℝ) (a : ℝ) :
      realL2 (ρ.restrict (F.e.exp '' closedBall 0 a)) (regularise C φ Z) =
      Real.sqrt (∫ x in closedBall 0 a, (leftSmooth C k Z x)^2 ∂ν) := by
    exact (realL2_exp ν (e := F.e) (leftSmooth C (asSchwartz φ) Z) a).trans (by rw [eq])
  change Real.sqrt (∫ x in closedBall 0 (1/4), (leftSmooth C k W x)^2 ∂ν) ≤ _
  rw [← norm]
  apply gain (regularise_smooth C φ W) hU
  · rw [norm,one_mul,pow_mul]
    exact houter
  · rw [regularise_heat C X φ W T hy,norm,one_mul,pow_mul]
    exact hrows none
  · intro j hj ne
    have hc : T.clock ≠ some j := fun h =>
      ne (congrArg X (Option.some.inj (h.symm.trans hy)))
    rw [regularise_square C X φ W j,norm,one_mul,pow_mul]
    exact hrows (some ⟨j,hj,hc⟩)
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨ψ,hψ,supp,sz⟩ := hr pos m (le_max_right _ _) K hK.support hK.centred.cancels
      (hK.size.mono (Nat.zero_le _) le_rfl) x hx
    have he := average_agrees C ν F.D A W K η (pow_pos pos l)
      (inv_pos.mpr (pow_pos pos 2)) x hψ
    have eu : regularise C φ W = leftSmooth C k W ∘ F.e.exp.symm := by
      funext g
      rw [regularise,eq]; rfl
    rw [eu,he, mul_div_right_comm]
    exact pair W bound (pow_pos pos l) (inv_pos.mpr (pow_pos pos 2)) hK.centred hψ supp (by positivity) sz

include eig hy in
theorem fixed_rows {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {q α : ℝ} (hq : 1 < q) (ha : 0 < α) : FixedRows F A ν hq T v μ α (fun _ => 2) := by
  obtain ⟨_,hl,inner⟩ := interior_estimate F A ν T v eig hy
  exact rows_of_interior F A ν T v hq ha hl inner

end QINilpotent.PaperI.Estimates.Heat.Energy
