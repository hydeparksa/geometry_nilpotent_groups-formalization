module

public import QINilpotent.PaperII.AuditGrading.Dilation

/-! Test the distance by continuous functions having Lipschitz constant one along every horizontal segment. Finite products of such segments reach every group element. -/
@[expose] public section
namespace QINilpotent.PaperII.Audit
open Module MeasureTheory Measure Filter Topology Set Metric NNReal Weak
open scoped ContDiff

variable {G L V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {W : ℕ → Submodule ℝ L} {c : ℕ}


structure Probe (e : ExpChart G L) (i : V →ₗ[ℝ] L) (f : G → ℝ) : Prop where
  cont : Continuous f
  line : ∀ x v, |f (x * e.exp (i v)) - f x| ≤ ‖v‖

def steps (e : ExpChart G L) (i : V →ₗ[ℝ] L) : Subgroup G where
  carrier := {g | ∃ C : ℝ, ∀ f, Probe e i f → ∀ x, |f (x*g) - f x| ≤ C}
  one_mem' := ⟨0,fun _ _ _ => by simp⟩
  mul_mem' := by
    rintro g k ⟨C,p⟩ ⟨D,q⟩
    refine ⟨D+C,fun f a x => ?_⟩
    rw [← mul_assoc]
    exact (abs_sub_le _ (f (x*g)) _).trans (add_le_add (q f a _) (p f a _))
  inv_mem' := by
    rintro g ⟨C,p⟩
    exact ⟨C,fun f a x => by rw [abs_sub_comm]; simpa using p f a (x*g⁻¹)⟩

def values (e : ExpChart G L) (i : V →ₗ[ℝ] L) (x y : G) : Set ℝ :=
  {t | ∃ f, Probe e i f ∧ t = |f x - f y|}

noncomputable def separation (e : ExpChart G L) (i : V →ₗ[ℝ] L) (x y : G) : ℝ :=
  sSup (values e i x y)

omit [IsTopologicalGroup G] in
theorem separation_le {x y : G} {r : ℝ} (p : 0 ≤ r)
    (b : ∀ f, Probe e i f → |f x - f y| ≤ r) : separation e i x y ≤ r := by
  apply Real.sSup_le _ p
  rintro _ ⟨f,a,rfl⟩
  exact b f a

omit [IsTopologicalGroup G] in
theorem separation_nonneg (e : ExpChart G L) (i : V →ₗ[ℝ] L) (x y : G) : 0 ≤ separation e i x y := by
  apply Real.sSup_nonneg
  rintro _ ⟨f,_,rfl⟩
  exact abs_nonneg _

variable [FiniteDimensional ℝ L] (h : Layers e i W c)

include h in
theorem Layers.bound {f : G → ℝ} (a : Probe e i f) (x y : G) : |f x - f y| ≤ separation e i x y := by
  have b : y⁻¹*x ∈ steps e i := by
    rw [h.all (S := steps e i) (fun v => ⟨‖v‖,fun _ p g => p.line g v⟩)]
    exact Subgroup.mem_top _
  obtain ⟨C,p⟩ := b
  apply le_csSup _ (show |f x - f y| ∈ values e i x y from ⟨f,a,rfl⟩)
  refine ⟨C,?_⟩
  rintro _ ⟨u,n,rfl⟩
  simpa only [mul_inv_cancel_left] using p u n y

end QINilpotent.PaperII.Audit
