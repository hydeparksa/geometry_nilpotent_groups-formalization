module

public import QINilpotent.PaperI.AuditSystems.Bounds

/-! Precomposition by invariant operators preserves the high estimate with either exterior norm. The compact error of a divergence has the same control. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates.WeakTests
open Module Set
open Scaling Filter Topology MeasureTheory Measure PaperII PaperII.Weak Metric
open QINilpotent.PaperI.Estimates.Uniform
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff

variable {G L Ω : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    [MeasurableSpace Ω] {μ : Measure Ω}
    [MeasurableSpace L] {ν : Measure L} {q : Bool}

noncomputable def act (Ω : Type*) :
    End ℝ (Kernel e) →ₗ[ℝ] End ℝ (Samples e Ω) where
  toFun T := {
    toFun f := f.comp T
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  map_add' S T := LinearMap.ext fun f => LinearMap.ext fun φ => f.map_add (S φ) (T φ)
  map_smul' r T := LinearMap.ext fun f => LinearMap.ext fun φ => f.map_smul r (T φ)

noncomputable def op [IsTopologicalGroup G] (Ω : Type*) (law : smoothLaw e) :
    L →ₗ[ℝ] End ℝ (Samples e Ω) where
  toFun v := act Ω (-(testField law univ v))
  map_add' v w := by
    rw [map_add,← map_add (act (e := e) Ω)]
    exact congrArg (act Ω) (neg_add (testField law univ v) (testField law univ w))
  map_smul' r v := by
    rw [map_smul,RingHom.id_apply,← map_smul (act (e := e) Ω)]
    exact congrArg (act Ω) (smul_neg r (testField law univ v)).symm

omit [MeasurableSpace Ω] [MeasurableSpace L] in
theorem op_apply [IsTopologicalGroup G] (law : smoothLaw e)
    (x : L) (u : Samples e Ω) (φ : Kernel e) :
    op Ω law x u φ = -u (testField law univ x φ) := map_neg u _

variable {u : Samples e Ω} [IsTopologicalGroup G] [FiniteDimensional ℝ L]
    [BorelSpace L] [IsAddHaarMeasure ν]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ} (H : Stratified e δ i c)
    [IsProbabilityMeasure μ]

theorem Good.derivative (h : Good μ q ν u) (x : L) :
    Good μ q ν (op Ω (stratifiedLaw H) x u) := by
  obtain ⟨m,h⟩ := h
  refine ⟨c*(m-1),fun K hK => ?_⟩
  obtain ⟨b,D,hD,r⟩ := h K hK
  obtain ⟨A,hA,t⟩ := field_size (stratifiedLaw H) hK b x
  refine ⟨b+1,_,hD.scale hA.le,fun φ hs hc ha => ?_⟩
  refine r.bound (pairing μ u) (hs.field (stratifiedLaw H) x).neg
    ((((hc.words H).anyField H x).neg).ordinary H le_rfl) hA ?_
  simpa only [mul_one] using (t hs ha).neg

include H in
theorem Good.times {p : L → ℝ} (hp : ContDiff ℝ ∞ p) {a b : ℕ}
    (sc : Scales e δ a b p) (h : Good μ q ν u) :
    Good μ q ν (act Ω (timesTest hp) u) := by
  obtain ⟨m,h⟩ := h
  refine ⟨c*(m-1)+1+a,fun K hK => ?_⟩
  obtain ⟨d,D,hD,r⟩ := h K hK
  obtain ⟨A,hA,t⟩ := times_size (e := e) hp hK d
  refine ⟨d,_,hD.scale hA.le,fun φ hs hc ha => ?_⟩
  refine r.bound (pairing μ u) (hs.times hp) (hc.times H hp sc (by omega)) hA ?_
  simpa only [mul_one] using t hs ha

omit [IsTopologicalGroup G] in
theorem Good.of_ordinary (h : ∀ x : L, Good μ q ν (act Ω (ordinary x) u)) :
    Good μ q ν u := by
  let f (j : Fin (finrank ℝ L)) := act Ω (ordinary (finBasis ℝ L j)) u
  choose ord h' using show ∀ j, Good μ q ν (f j) from fun j => h _
  obtain ⟨m,hm⟩ := Finite.exists_le ord
  refine ⟨m+1,fun K hK => ?_⟩
  obtain ⟨K',k,t⟩ := ordinary_decomposition ν e hK
  choose d D hD r using fun j => h' j K' k
  obtain ⟨b,hb⟩ := Finite.exists_le d
  obtain ⟨A,hA,g⟩ := t b
  refine ⟨b,_,(Allowance.sum (s := Finset.univ) (K := D) fun j _ => hD j).scale hA.le,fun φ hs hc ha => ?_⟩
  obtain ⟨v,hv,eq⟩ := g hs hc ha
  have ht (j) := (r j).bound (pairing μ (f j)) (hv j).1 ((hv j).2.1.mono (hm j)) hA
    ((hv j).2.2.mono (hb j) le_rfl)
  have he : u φ = fun n o => ∑ j, f j (v j) n o := by
    rw [← eq,_root_.map_sum]
    funext n o
    simp only [Finset.sum_apply]
    rfl
  rw [he]
  simpa only [Finset.mul_sum] using Control.sum Finset.univ ht

end QINilpotent.PaperI.Estimates.WeakTests
