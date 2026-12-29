module

public import QINilpotent.PaperI.MovingBelow.Product
public import QINilpotent.PaperI.MovingComponent.Scaling
public import QINilpotent.PaperI.MovingObserve.Product

/-! On each ergodic component, the lower geometric sequence reads the product of the component's first coordinates. -/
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
    {n : ℕ} (W : Free.Model (letters Q) n) (hc : c ≤ n)

variable {B : Set G} {E : Set H} (T : Family e d B E)
    {Ω : Type u} [TopologicalSpace Ω] [CompactSpace Ω] [T2Space Ω]
    [SecondCountableTopology Ω] (π : Ω ≃ₜ T.carrier)
variable [MeasurableSpace W.G] [BorelSpace W.G] (ν : Measure W.G)
    [IsHaarMeasure ν] [IsInvInvariant ν] [IsMulRightInvariant ν]

variable (φ : Mollifier W.e ν) {l : ℕ} (p : Fin l → Dual ℝ (letters Q)) (X : Fin l → letters Q)

variable [MeasurableSpace Ω] [BorelSpace Ω] {μ : ProbabilityMeasure Ω}
    (inv : (T.motion π).Invariant μ)

open Radii

omit [MeasurableSpace W.G] [BorelSpace W.G] [MeasurableSpace Ω] [BorelSpace Ω]
    [T2Space Ω] [CompactSpace Ω] [SecondCountableTopology Ω] in
theorem scalar_zero (p : Dual ℝ (letters Q)) (ω : Ω) :
    scalar Φ W hc p (π ω).val 1 = 0 := by
  rw [scalar,map_one,T.based π,log_one,map_zero,map_zero]

include inv in
theorem component_product (erg : (T.motion π).Ergodic μ) {a : ℕ} (ha : 0 < a) :
    Tendsto (fun j => ∫ ω, observable Φ W hc T π ν φ.test p X (low a j) ω ∂(μ : Measure Ω))
      atTop (𝓝 (∏ i, p i (block Φ T π μ (X i)))) := by
  have : LocallyCompactSpace W.G := W.e.exp.symm.isClosedEmbedding.locallyCompactSpace
  have : SecondCountableTopology W.G := W.e.exp.symm.secondCountableTopology
  choose L hL using fun i => scalar_lip Φ W hc T π inv (p i)
  choose A a₀ est using fun i => entry_bound Φ W hc T π ν φ.test (p i) (X i) inv
  obtain ⟨B,hB,b⟩ := upper_constant A
  let f (i : Fin l) (j : ℕ) (y : W.G) (ω : Ω) :=
    (low a j i)⁻¹ * scalar Φ W hc (p i) (π ω).val (W.D.δ (low a j i) y)
  let c (i : Fin l) := character W ((p i).comp (block Φ T π μ))
  have pos (i : Fin l) (j : ℕ) := zero_lt_one.trans_le (low_one a j i)
  have he (i : Fin l) : test ν (cut W (X i) φ.test) (c i) = p i (block Φ T π μ (X i)) := by
    rw [show c i = _ from rfl,cut_character,φ.mass,one_mul]
    rfl
  have cf (i : Fin l) (j : ℕ) : Continuous (Function.uncurry (f i j)) :=
    continuous_const.mul ((scalar_cont Φ W hc T π (p i)).comp
      (continuous_snd.prodMk ((W.D.continuous (pos i j)).comp continuous_fst)))
  have bf (i : Fin l) (j : ℕ) (y : W.G) (ω : Ω) : |f i j y ω| ≤ L i * dist 1 y := by
    have h := normal_increment W (hL i ω) (pos i j) 1 y
    rwa [one_mul,scalar_zero,sub_zero] at h
  have t := tests_product (μ : Measure Ω) ν (fun i => cut W (X i) φ.test) f c
    (fun i y => L i * dist 1 y) (fun _ => continuous_const.mul (continuous_const.dist continuous_id'))
    cf bf (fun i y => lower_moments Φ T π inv erg W hc (p i) y ha i)
    (B := B) (fun i j ω => (est i _ (pos i j) ω).trans (b i)) Finset.univ
  simp_rw [he] at t
  exact t

end QINilpotent.PaperI.Moving
