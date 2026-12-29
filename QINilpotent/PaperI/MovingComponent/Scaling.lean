module

public import QINilpotent.PaperI.MovingComponent.Data
public import QINilpotent.PaperI.MovingScales.Two

/-! On each ergodic component, rescaled first coordinates of any fixed free word converge in all finite moments. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric Measure
open scoped NNReal

open Hull
universe u
variable {G : Type*} {L : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {c : ℕ} {C : CentralFiltration e c} (P : Split C)

variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart H M} {m : ℕ} {D : CentralFiltration d m} (Q : Split D)

variable {P Q} (Φ : Identification P Q)

variable {B : Set G} {E : Set H} (T : Family e d B E)
    {Ω : Type u} [TopologicalSpace Ω] [CompactSpace Ω] [T2Space Ω]
    [SecondCountableTopology Ω] (π : Ω ≃ₜ T.carrier)

variable [MeasurableSpace Ω] [BorelSpace Ω] {μ : ProbabilityMeasure Ω}
    (inv : (T.motion π).Invariant μ) (erg : (T.motion π).Ergodic μ)

variable {n : ℕ} (W : Free.Model (letters Q) n) (hc : c ≤ n)
    (p : Dual ℝ (letters Q)) (y : W.G)

include inv erg

theorem scalar_moments :
    MomentLimit (μ : Measure Ω) atTop
      (fun j ω => (radius j)⁻¹ * scalar Φ W hc p (π ω).val (W.D.δ (radius j) y))
      (character W (p.comp (block Φ T π μ)) y) := by
  obtain ⟨Ψ,s⟩ := component_limit (P := P) (Q := Q) T π inv erg
  obtain ⟨a,ha,t⟩ := source_limit Φ W hc radius_large y
  have v := (s.limit.along tendsto_id t).linear (p.comp (projection Q))
  have he : projection Q (Ψ a) = block Φ T π μ (W.H.horizontal.p y) := by
    apply Subtype.ext
    apply Subtype.ext
    change Q.pr 0 (Ψ a) = Q.pr 0 (jetMean T π μ (letter Φ (W.H.horizontal.p y)))
    calc
      _ = Q.pr 0 (Ψ (P.pr 0 a)) := by rw [← s.blocks,Q.pr_pr]
      _ = _ := by rw [s.first,ha]; rfl
  rw [LinearMap.comp_apply,he] at v
  refine v.congr (.of_forall fun j => ae_of_all _ fun ω => ?_)
  simp only [Function.id_def,Cocycle.scaled,Cocycle.arg,dy,inv_inv,logAt,
    P.cancel (radius_pos j).ne',e.exp.apply_symm_apply,LinearMap.comp_apply,
    projection_dil,map_smul p,smul_eq_mul,scalar]
  rfl

theorem lower_moments {l d : ℕ} (hd : 0 < d) (i : Fin l) :
    MomentLimit (μ : Measure Ω) atTop
      (fun j ω => (Radii.low d j i)⁻¹ * scalar Φ W hc p (π ω).val (W.D.δ (Radii.low d j i) y))
      (character W (p.comp (block Φ T π μ)) y) := by
  have t : Tendsto (fun j : ℕ => (d+i.val)*j) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_mul_of_pos_left j (by omega)) tendsto_id
  have h := (scalar_moments Φ T π inv erg W hc p y).comp t
  simpa only [Radii.low_eq,radius_eq,pow_mul] using h

end QINilpotent.PaperI.Moving
