module

public import QINilpotent.PaperII.AuditOnto.Embedding

/-! Any two norms on the same first stratum give the same class of bilipschitz maps. We allow two different normed spaces parametrising that stratum. -/
@[expose] public section
namespace QINilpotent.PaperII.Audit
open Module Set Filter Topology Metric NNReal

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] {j : U →ₗ[ℝ] L}

include H

theorem same_layer (u : Function.Injective j) (eq : j.range = i.range) :
    Stratified e D j c := by
  have t (k : ℕ) : stratum e j k = stratum e i k := by
    induction k with
    | zero => exact eq
    | succ k ih =>
      rw [stratum,stratum,ih]
      congr 1
      ext z
      constructor
      · rintro ⟨v,y,m,rfl⟩
        obtain ⟨w,a⟩ := eq.le (show j v ∈ j.range from ⟨v,rfl⟩)
        exact ⟨w,y,m,by rw [a]⟩
      · rintro ⟨v,y,m,rfl⟩
        obtain ⟨w,a⟩ := eq.ge (show i v ∈ i.range from ⟨v,rfl⟩)
        exact ⟨w,y,m,by rw [a]⟩
  refine ⟨H.smooth,u,?_,by simp only [t,H.total],by rw [t,H.stop]⟩
  intro r hr v
  obtain ⟨w,a⟩ := eq.le (show j v ∈ j.range from ⟨v,rfl⟩)
  rw [map_smul,← a,H.scale hr,map_smul]

variable [FiniteDimensional ℝ L] [FiniteDimensional ℝ V] [FiniteDimensional ℝ U]
    [IsIsometricSMul G G]

theorem norm_independent (u : Function.Injective j) (eq : j.range = i.range) (F : G → G) :
    bilipschitz e i F ↔ bilipschitz e j F := by
  have h := same_layer H u eq
  constructor
  · intro l
    obtain ⟨B,_,_,rfl,hb,hc⟩ := equivalence H l
    exact bilipschitz_of_inverse h hb hc
  intro l
  obtain ⟨B,_,_,rfl,hb,hc⟩ := equivalence h l
  exact bilipschitz_of_inverse H hb hc

end QINilpotent.PaperII.Audit
