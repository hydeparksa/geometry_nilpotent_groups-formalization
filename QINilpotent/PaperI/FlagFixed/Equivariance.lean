module

public import QINilpotent.PaperI.FlagFixed.Positive

/-! Only the incidence of non-zero entries matters. Every symmetry of that relation fixes the response to an invariant trial. -/
@[expose] public section
namespace QINilpotent.PaperI.Flag
open Module Set
open Filter Topology Metric MeasureTheory Measure PaperII.Degree
open scoped ContDiff

variable {V Z : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup Z] [Module ℝ Z] {t : Triple V Z} {g : V ≃ₗ[ℝ] V}

def Symmetry (t : Triple V Z) (g : V ≃ₗ[ℝ] V) :=
  ∀ x y z, t.T (g x) (g y) (g z) = 0 ↔ t.T x y z = 0

def Invariant (t : Triple V Z) (S : Submodule ℝ V) :=
  ∀ g, Symmetry t g → ∀ x, g x ∈ S ↔ x ∈ S

theorem symmetry_of_pair {k : Z ≃ₗ[ℝ] Z}
    (h : ∀ x y z, t.T (g x) (g y) (g z) = k (t.T x y z)) : Symmetry t g := by
  intro x y z
  rw [h,map_eq_zero_iff _ k.injective]

theorem Symmetry.symm (h : Symmetry t g) : Symmetry t g.symm := by
  intro x y z
  simpa using (h (g.symm x) (g.symm y) (g.symm z)).symm

theorem Trial.symmetric {s : Finset (Submodule ℝ V)}
    (inv : ∀ S ∈ s, Invariant t S) (u : s → ℝ) (h : Symmetry t g) (x : V) :
    (ofCube s u).a (g x) = (ofCube s u).a x := by
  classical
  unfold ofCube
  dsimp only
  congr 2
  exact Finset.sum_congr rfl fun S _ => by simp [inv S.val S.property g h x]

theorem Trial.equivariant {u : Trial V} (θ : ℝ) (h : Symmetry t g)
    (inv : ∀ x, u.a (g x) = u.a x) (x : V) :
    (u.response t θ).val (g x) = (u.response t θ).val x := by
  have d : u.costs t θ (g x) = u.costs t θ x := by
    ext r
    simp only [costs,mem_insert_iff,mem_ofPred_eq]
    apply or_congr_right
    constructor
    · rintro ⟨y,z,n,e⟩
      obtain ⟨v,rfl⟩ := g.surjective y
      obtain ⟨w,rfl⟩ := g.surjective z
      rw [inv,inv] at e
      exact ⟨v,w,mt (h _ _ _).mpr n,e⟩
    · rintro ⟨y,z,n,e⟩
      exact ⟨g y,g z,mt (h _ _ _).mp n,by rw [inv,inv,e]⟩
  simp only [response,cost,d]

end QINilpotent.PaperI.Flag
