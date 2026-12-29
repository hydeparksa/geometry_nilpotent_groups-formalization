module

public import QINilpotent.PaperI.AreaCurl.Consequences
public import QINilpotent.PaperI.AreaPlane.Vertical

/-! The critical estimate for all linear observations and all bilinear forms on the first layer. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
variable {Ω G L V : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ}
    {H : Stratified e δ i c} {σ : DyadicLaw G} [MeasurableSpace G] [BorelSpace G]
    {ν : Measure G} [IsHaarMeasure ν] [MeasurableSpace L]
    {Y Z : L} {s d : ℝ} {F K F' K' : G → Ω → ℝ}
variable {U : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
    {S : Action G (Hilbert μ)} {R : Potential S T} {A B : Coefficients Ω U} {a : ℝ}


structure CriticalPair (H : Stratified e δ i c) (ν : Measure G) [IsFiniteMeasureOnCompacts ν]
    (σ : DyadicLaw G) (Y Z : L) (s d : ℝ) (R : Potential S T)
    (A B : Coefficients Ω U) : Prop where
  row : ∀ l : Dual ℝ U, Curl H ν σ μ Y Z s d (fun g ω => l (R.f g ω)) (fun _ _ => 0)
  area : ∀ τ : U →ₗ[ℝ] Dual ℝ U, Curl H ν σ μ Y Z s d
    (fun g ω => τ (R.f g ω) (A.v (R.P.shift g ω)))
    (fun g ω => τ (R.f g ω) (B.v (R.P.shift g ω)))

variable [FiniteDimensional ℝ L] [IsProbabilityMeasure μ] [SFinite ν]
    [IsInvInvariant ν] [ν.IsMulRightInvariant] [BorelSpace L]
    [IsAddHaarMeasure (ν.map e.exp.symm)]
    (v : Basis Bool ℝ V) (l : Letters σ e (fun j => i (v j)) (fun j => cond j (2*s) a))
    (hY : Equations R e (i (v false)) A) (hZ : Equations R e (i (v true)) B)

variable {S₀ : Action G (Hilbert μ)} (P₀ : Spatial S₀) (hs₀ : S₀.Strong)
    (W : ∀ b : Dual ℝ U, ∃ f₀ : G → Hilbert μ,
      Vertical e ν σ S S₀ (i (v false)) (i (v true)) s
        (R.row b) f₀ (hY.speed b) (hZ.speed b))

include l P₀ hs₀ W in
theorem critical_product (hs : 0 < s) (ha : s < a) (b c : Dual ℝ U) :
    Curl H ν σ μ (i (v false)) (i (v true)) s (a-s)
      (fun g ω => b (R.f g ω) * c (A.v (R.P.shift g ω)))
      (fun g ω => b (R.f g ω) * c (B.v (R.P.shift g ω))) := by
  obtain ⟨_,u⟩ := W b
  obtain ⟨_,w⟩ := W c
  obtain ⟨_,_,t⟩ := l.shrinks H v
  have I : Letter e σ S (i (v false)) a := l.letter R.strong R.P false
  have I₀ : Letter e σ S₀ (i (v false)) a := l.letter hs₀ P₀ false
  have J : Letter e σ S (i (v true)) (2*s) := l.letter R.strong R.P true
  exact ⟨_,_,area_cont (σ := σ) hY b c,area_cont (σ := σ) hZ b c,
    fun n g => area_ae hY b c n g,fun n g => area_ae hZ b c n g,
    (u.critical w I I₀ J (stratifiedLaw H) t hs ha).high⟩

include l P₀ hs₀ W in
theorem critical_pair [FiniteDimensional ℝ U] (hs : 0 < s) (ha : s < a) :
    CriticalPair H ν σ (i (v false)) (i (v true)) s (a-s) R A B := by
  constructor
  · intro b
    obtain ⟨_,u⟩ := W b
    have J : Letter e σ S (i (v true)) (2*s) := l.letter R.strong R.P true
    exact .on_left (R.regular b).continuous (R.row_ae b) (u.first J (stratifiedLaw H) _).high
  intro τ
  let b := finBasis ℝ U
  have hi (j) := critical_product (H := H) v l hY hZ P₀ hs₀ W hs ha (b.coord j) (τ (b j))
  refine (Curl.sum Finset.univ (fun j _ => hi j)).congr ?_ ?_
  · intro g
    refine Eventually.of_forall fun ω => ?_
    let y := A.v (R.P.shift g ω)
    simpa only [_root_.map_sum,map_smul,LinearMap.smul_apply,smul_eq_mul,Basis.coord_apply,
      LinearMap.flip_apply,y] using congrArg (τ.flip y) (b.sum_repr (R.f g ω))
  intro g
  refine Eventually.of_forall fun ω => ?_
  let y := B.v (R.P.shift g ω)
  simpa only [_root_.map_sum,map_smul,LinearMap.smul_apply,smul_eq_mul,Basis.coord_apply,
    LinearMap.flip_apply,y] using congrArg (τ.flip y) (b.sum_repr (R.f g ω))

end QINilpotent.PaperI.Areas
