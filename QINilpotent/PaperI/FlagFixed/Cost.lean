module

public import QINilpotent.PaperI.FlagFixed.Trial

/-! The greatest cost of a non-zero two-slot test. At a fixed parameter it takes only finitely many values. -/
@[expose] public section
namespace QINilpotent.PaperI.Flag
open Module Set
open Filter Topology Metric MeasureTheory Measure PaperII.Degree
open scoped ContDiff

variable {V Z : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup Z] [Module ℝ Z] 
namespace Trial
variable (u : Trial V) (t : Triple V Z) (θ : ℝ)

def costs (x : V) : Set ℝ :=
  insert 0 {r | ∃ y z, t.T x y z ≠ 0 ∧ θ * (u.a y + u.a z) = r}

noncomputable def cost (x : V) : ℝ := sSup (u.costs t θ x)

theorem costs_finite : (⋃ x, u.costs t θ x).Finite := by
  refine (((u.finite.prod u.finite).image (fun a => θ * (a.1 + a.2))).insert 0).subset ?_
  intro r h
  obtain ⟨x,e | ⟨y,z,_,e⟩⟩ := mem_iUnion.mp h
  · exact Or.inl e
  · exact Or.inr ⟨(u.a y,u.a z),⟨mem_range_self y,mem_range_self z⟩,e⟩

theorem finite_at (x : V) : (u.costs t θ x).Finite :=
  (u.costs_finite t θ).subset (subset_iUnion _ x)

theorem realise (x : V) :
    u.cost t θ x = 0 ∨ ∃ y z, t.T x y z ≠ 0 ∧ θ * (u.a y + u.a z) = u.cost t θ x :=
  (u.finite_at t θ x).isCompact.sSup_mem ⟨0,mem_insert _ _⟩

theorem cost_finite : (Set.range (u.cost t θ)).Finite := by
  apply (u.costs_finite t θ).subset
  rintro _ ⟨x,rfl⟩
  exact mem_iUnion.mpr ⟨x,u.realise t θ x⟩

theorem cost_nonneg (x : V) : 0 ≤ u.cost t θ x :=
  le_csSup (u.finite_at t θ x).bddAbove (mem_insert _ _)

theorem le_cost {x y z : V} (h : t.T x y z ≠ 0) : θ * (u.a y + u.a z) ≤ u.cost t θ x :=
  le_csSup (u.finite_at t θ x).bddAbove (.inr ⟨y,z,h,rfl⟩)

theorem cost_le {x : V} {r : ℝ} (n : 0 ≤ r)
    (h : ∀ y z, t.T x y z ≠ 0 → θ * (u.a y + u.a z) ≤ r) : u.cost t θ x ≤ r := by
  rcases u.realise t θ x with e | ⟨y,z,k,e⟩
  · exact e.le.trans n
  · exact e.ge.trans (h y z k)

end Trial

end QINilpotent.PaperI.Flag
