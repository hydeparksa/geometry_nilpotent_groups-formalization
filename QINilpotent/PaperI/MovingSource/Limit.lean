module

public import QINilpotent.PaperI.MovingSource.Onto
public import QINilpotent.PaperI.MovingSmooth.Character

/-! At large scales the free homomorphism loses all but the first-layer markings in its first coordinate. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric Measure
open scoped NNReal

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {c : ℕ} {C : CentralFiltration e c} (P : Split C)

variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart H M} {m : ℕ} {D : CentralFiltration d m} (Q : Split D)

variable {P Q} (Φ : Identification P Q)
    {n : ℕ} (W : Free.Model (letters Q) n) (hc : c ≤ n)

variable {R : ℕ → ℝ} (hr : Tendsto R atTop atTop)

include hr in
theorem source_limit (x : W.G) :
    ∃ a : L, P.pr 0 a = letter Φ (W.H.horizontal.p x) ∧
      Tendsto (fun j => logAt P (R j) (sourceMap Φ W hc (W.D.δ (R j) x))) atTop (𝓝 a) := by
  obtain ⟨w,rfl⟩ := words_onto W.H x
  induction w with
  | nil =>
    refine ⟨0,by simp [wordPoint,W.H.horizontal.one],?_⟩
    simp only [wordPoint,map_one]
    exact logAt_fixed P hr 1
  | cons v w ih =>
    obtain ⟨a,ha,lim⟩ := ih
    have t : Tendsto (fun j => logAt P (R j)
        (sourceMap Φ W hc (W.D.δ (R j) (W.H.horizontal.lift v)))) atTop
        (𝓝 (P.pr 0 (letter Φ v))) := by
      refine (logAt_line P hr (letter Φ v)).congr' ?_
      filter_upwards [hr.eventually (eventually_gt_atTop 0)] with j hj
      rw [show W.D.δ (R j) (W.H.horizontal.lift v) = W.H.horizontal.lift (R j • v)
        from W.H.scale hj v,sourceMap,W.hom_lift,map_smul (letter Φ)]
    refine ⟨_,?_,by simpa only [wordPoint,map_mul] using logAt_mul_limit P hr lim t⟩
    have e₀ : P.pr 0 (letter Φ v) = letter Φ v := by
      rw [← letter_reading Φ,reading_letter]
    rw [P.first,ha,P.pr_pr,e₀,wordPoint,W.H.horizontal.add,Horizontal.lift,
      W.H.horizontal.proj,map_add]

noncomputable def scalar (p : Dual ℝ (letters Q)) (F : G → H) (x : W.G) :=
  p (projection Q (d.exp.symm (F (sourceMap Φ W hc x))))

variable {Φ}
include hr in
theorem ConeLimit.scalar_limit {F : ℕ → G → H} (lim : ConeLimit Φ R F)
    (p : Dual ℝ (letters Q)) (x : W.G) :
    Tendsto (fun j => (R j)⁻¹ * scalar Φ W hc p (F j) (W.D.δ (R j) x))
      atTop (𝓝 (character W p x)) := by
  obtain ⟨a,ha,t⟩ := source_limit Φ W hc hr x
  have v := ((p.comp (projection Q)).continuous_of_finiteDimensional.tendsto _).comp (lim _ a t)
  have he : projection Q (Φ.map a) = W.H.horizontal.p x := by
    apply Subtype.ext
    apply Subtype.ext
    change Q.pr 0 (Φ.map a) = _
    rw [Φ.first,ha]
    exact Φ.map.apply_symm_apply _
  rw [LinearMap.comp_apply,he] at v
  refine v.congr' (.of_forall fun j => ?_)
  simp only [Function.comp_apply,LinearMap.comp_apply,logAt,projection_dil,map_smul p,
    smul_eq_mul,scalar]

end QINilpotent.PaperI.Moving
