module

public import QINilpotent.PaperII.OrbitForms.Gap

/-! Selection on one leaf. Every visible orbit has a constant indicator.
Countability permits simultaneous evaluation at one point of the leaf. -/
@[expose] public section
namespace QINilpotent.PaperII.OrbitForms
open Module Filter Topology Set Metric NNReal Forms MeasureTheory Leaf
open MeasureTheory.Measure (IsAddHaarMeasure)
open scoped RealInnerProductSpace InnerProduct ContDiff
open MeasureTheory.Measure (IsHaarMeasure)
open Graph WeakMinor FormSpan MatrixGroup Variation Adapted Orbit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsAddHaarMeasure μ]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {χ : E → ℝ} {k l : ℝ≥0} {x : E} {d : ℕ} {w : Fin d → E}
    {f : E → V} {F : ℕ → E → V} {U : Filter ℕ} {α β : Form V d}
variable {a : E → ℝ} {v : Fin (d+1) → E} {G : Subgroup (V ≃ₗ[ℝ] V)}
    {R S : Submodule ℝ V} {A : V →L[ℝ] V}
variable {L : E →L[ℝ] V}
variable {n : ℕ} {ι : Type*} {P : ι → Submodule ℝ V} {i j : ι}

def Frame (G : Subgroup (V ≃ₗ[ℝ] V)) (P : ι → Submodule ℝ V) (L : E →L[ℝ] V) : Prop :=
  Function.Injective L ∧ ∃ i, Carries G (P i) L

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Separated.select (s : Separated (finrank ℝ E) G P)
    (t : Frame G P L) (v : Visible G (P i) L) : Carries G (P i) L := by
  obtain ⟨j,h⟩ := t.2
  by_cases u : i = j
  · exact u.symm ▸ h
  exact ((s i j u).hidden h v).elim

theorem single (h : LipschitzWith k f) (c : ApproximatesCoordinates μ f)
    (n : 2 ≤ finrank ℝ E) (p : PolarGroup G) (s : Separated (finrank ℝ E) G P)
    (t : ∀ᵐ x ∂μ, Frame G P (fderiv ℝ f x)) (i : ι) :
    ∃ b : ℝ, ∀ᵐ x ∂μ, flag G (P i) f x = b := by
  have b := bounded G (P i) f
  apply constant_of_rows (d := finrank ℝ E - 1) (by omega) c h b
  apply complete (R := P i) h b p
  · filter_upwards [t] with x e q
    apply s.select e
    by_contra v
    exact q (Set.indicator_of_notMem v _)
  intro A a β
  apply weighted
  filter_upwards [t] with x e
  obtain ⟨j,m⟩ := e.2
  by_cases r : i = j
  · subst j
    exact Or.inl (flag_one.mpr (m.visible p e.1))
  exact Or.inr ((s i j r).zero m a (by omega) β)

theorem selection [Countable ι] (h : LipschitzWith k f) (c : ApproximatesCoordinates μ f)
    (n : 2 ≤ finrank ℝ E) (p : PolarGroup G) (s : Separated (finrank ℝ E) G P)
    (t : ∀ᵐ x ∂μ, Frame G P (fderiv ℝ f x)) :
    ∃ i, ∀ᵐ x ∂μ, Carries G (P i) (fderiv ℝ f x) := by
  choose b z using single h c n p s t
  obtain ⟨x,e,r⟩ := (t.and (ae_all_iff.mpr z)).exists
  obtain ⟨i,m⟩ := e.2
  have v := flag_one.mpr (m.visible p e.1)
  refine ⟨i,?_⟩
  filter_upwards [t,z i] with y q a
  exact s.select q (flag_one.mp (a.trans ((r i).symm.trans v)))

end QINilpotent.PaperII.OrbitForms
