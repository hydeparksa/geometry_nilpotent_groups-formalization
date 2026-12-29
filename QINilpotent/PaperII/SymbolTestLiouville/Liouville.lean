module

public import QINilpotent.PaperII.SymbolTestLiouville.Pairing

/-! Haar invariance promotes horizontal constancy to an almost everywhere
constant coefficient. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolTest
open Forms Weak FiniteType MeasureTheory Measure
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    [MeasurableSpace G] [BorelSpace G] {vol : Measure G} [IsHaarMeasure vol]
    {u : G → ℝ} {a : Functional e univ} {v : L} {m : ℕ} {l : smoothLaw e}

variable [LocallyCompactSpace G] [SecondCountableTopology G] [FiniteDimensional ℝ L]

theorem ae_constant [IsMulRightInvariant vol] (hu : LocalField vol u)
    (h : ∀ g, ∀ᵐ x ∂vol, u (x*g) = u x) : ∃ t, ∀ᵐ x ∂vol, u x = t := by
  let t := hu.measurable.aemeasurable
  let w := t.mk u
  have mw : Measurable w := t.measurable_mk
  have all : ∀ᵐ x ∂vol, ∀ᵐ g ∂vol, w (x*g) = w x := by
    refine (ae_ae_comm (p := fun x g => w (x*g) = w x)
      (measurableSet_eq_fun (mw.comp (measurable_fst.mul measurable_snd))
        (mw.comp measurable_fst))).mpr ?_
    filter_upwards with g
    filter_upwards [h g,t.ae_eq_mk,(quasiMeasurePreserving_mul_right vol g).ae t.ae_eq_mk]
      with x hx h1 h2
    exact h2.symm.trans (hx.trans h1)
  obtain ⟨x,hx⟩ := all.exists
  refine ⟨w x,?_⟩
  filter_upwards [t.ae_eq_mk,(measurePreserving_mul_left vol x⁻¹).quasiMeasurePreserving.ae hx]
    with y a d
  rw [a]
  simpa only [mul_inv_cancel_left] using d

theorem Represents.constant (H : Stratified e D i c) (h : Represents vol a u)
    (hu : LocalField vol u) {C : ℝ} (b : ∀ᵐ x ∂vol, ‖u x‖ ≤ C)
    (z : killed (horizontal (stratifiedLaw H) univ i) m a) :
    ∃ t, ∀ᵐ x ∂vol, u x = t := by
  let : MeasurableSpace L := borel L
  have : BorelSpace L := ⟨rfl⟩
  have := haar_right e D vol H.smooth
  let S : Subgroup G := {
    carrier := {g | ∀ᵐ x ∂vol, u (x*g) = u x}
    one_mem' := by simp
    mul_mem' := by
      intro g k p q
      filter_upwards [p,(quasiMeasurePreserving_mul_right vol g).ae q] with x a d
      rw [← mul_assoc]
      exact d.trans a
    inv_mem' := by
      intro g p
      filter_upwards [(quasiMeasurePreserving_mul_right vol g⁻¹).ae p] with x a
      simpa only [inv_mul_cancel_right] using a.symm }
  have t : (H.horizontal.lines ⊤).generators ⊆ (S : Set G) := by
    intro g hg
    obtain ⟨v,_,rfl⟩ := (H.horizontal.mem_generators ⊤).mp hg
    have d := h.annihilates hu b (l := stratifiedLaw H) (v := i v) (z.power v)
    change ∀ᵐ y ∂vol, u (y * e.exp (i v)) = u y
    simpa only [one_smul] using d.shift_eq (stratifiedLaw H) hu 1
  have p := (Subgroup.closure_le _).mpr t
  rw [show Subgroup.closure _ = ⊤ from H.generates] at p
  exact ae_constant hu fun g => p (Subgroup.mem_top g)

end SymbolTest

end QINilpotent.PaperII
