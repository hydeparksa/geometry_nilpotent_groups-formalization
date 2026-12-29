module

public import QINilpotent.PaperI.ConeContact.Higher

/-! Scalar test pairings and pointwise values have exactly the same linear constraints on the first displacement. -/
@[expose] public section
namespace QINilpotent.PaperI.Cones
open Module Set
open PaperII PaperII.Weak PaperII.FiniteType Filter Topology NNReal MeasureTheory Measure

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c) {B : G → G}
    [MeasurableSpace G] [BorelSpace G] (ρ : Measure G)
    [IsFiniteMeasureOnCompacts ρ] [IsOpenPosMeasure ρ] (b : Centred D B)

noncomputable def jets : Components V L (Functional e univ) :=
  components (offset_cont H b) (middle_cont H b) (third_cont H b) ρ e

omit [IsOpenPosMeasure ρ] in
theorem jets_apply (p : Dual ℝ V) : (jets H ρ b).u p =
    regular ρ e univ (coordinates (offset_cont H b) p) := rfl

theorem sample_vanish (p : Dual ℝ V) :
    (∀ l, p (sample (jets H ρ b) l) = 0) ↔ ∀ x, p (offset H.horizontal B x) = 0 := by
  simp only [sample_apply,jets_apply]
  let q := coordinates (offset_cont H b) p
  let a := regular ρ e univ
  constructor
  · intro h
    have z : a q = 0 := by
      by_contra n
      obtain ⟨l,m,_⟩ := Submodule.exists_le_ker_of_notMem
        (show a q ∉ (⊥ : Submodule ℝ (Functional e univ)) from n)
      exact m (h l)
    have v : q = 0 := regular_injective ρ (e := e) (z.trans (map_zero a).symm)
    exact fun x => DFunLike.congr_fun v x
  · intro h l
    have z : q = 0 := ContinuousMap.ext fun x => h x
    change l (a q) = 0
    rw [z,map_zero,map_zero]

theorem samples_mem (E : Submodule ℝ V) :
    (∀ l, sample (jets H ρ b) l ∈ E) ↔ ∀ x, offset H.horizontal B x ∈ E := by
  constructor
  · intro h x
    by_contra n
    obtain ⟨p,m,k⟩ := Submodule.exists_le_ker_of_notMem n
    exact m ((sample_vanish H ρ b p).mp (fun l => k (h l)) x)
  · intro h l
    by_contra n
    obtain ⟨p,m,k⟩ := Submodule.exists_le_ker_of_notMem n
    exact m ((sample_vanish H ρ b p).mpr (fun x => k (h x)) l)

end QINilpotent.PaperI.Cones
