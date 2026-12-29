module

public import QINilpotent.PaperII.Detection.Factor

/-! An invariant complex line written in real coordinates. Its
infinitesimal action has abelian image and kills the derived algebra. -/
@[expose] public section
namespace QINilpotent.PaperII.Detection
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots Orbit Representation Homology
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {x y : V}

def onLine (x y u v : V) : Prop :=
  ∃ a b : ℝ, u = a • x - b • y ∧ v = a • y + b • x

omit [FiniteDimensional ℝ V]

theorem onLine.extend {ι : Type*} (e : Basis ι ℝ V)
    (h : ∀ i, onLine x y (A (e i)) (B (e i))) (z : V) : onLine x y (A z) (B z) := by
  have m : z ∈ Submodule.span ℝ (range e) := by rw [e.span_eq]; trivial
  induction m using Submodule.span_induction with
  | mem z a => obtain ⟨i,rfl⟩ := a; exact h i
  | zero => exact ⟨0,0,by simp,by simp⟩
  | add z w _ _ f g =>
    obtain ⟨a,b,c,d⟩ := f
    obtain ⟨i,j,k,l⟩ := g
    refine ⟨a+i,b+j,?_,?_⟩
    · rw [map_add,c,k]; module
    · rw [map_add,d,l]; module
  | smul t z _ f =>
    obtain ⟨a,b,c,d⟩ := f
    refine ⟨t*a,t*b,?_,?_⟩
    · rw [map_smul,c]; module
    · rw [map_smul,d]; module

theorem onLine.commutes (h : onLine x y (X x) (X y)) (k : onLine x y (Y x) (Y y)) :
    br X Y x = 0 ∧ br X Y y = 0 := by
  obtain ⟨a,b,c,d⟩ := h
  obtain ⟨i,j,k,l⟩ := k
  change X (Y x) - Y (X x) = 0 ∧ X (Y y) - Y (X y) = 0
  simp only [c,d,k,l,map_smul,map_sub,map_add]
  constructor <;> module

theorem onLine.derived_zero (h : ∀ X ∈ T, onLine x y (X x) (X y))
    (m : A ∈ derived T) : A x = 0 ∧ A y = 0 := by
  unfold derived at m
  induction m using Submodule.span_induction with
  | mem A m =>
    obtain ⟨X,p,Y,q,rfl⟩ := m
    exact (h _ p).commutes (h _ q)
  | zero => exact ⟨rfl,rfl⟩
  | add A B _ _ f g =>
    change A x + B x = 0 ∧ A y + B y = 0
    rw [f.1,f.2,g.1,g.2,zero_add]
    exact ⟨rfl,rfl⟩
  | smul t A _ f =>
    change t • A x = 0 ∧ t • A y = 0
    rw [f.1,f.2,smul_zero]
    exact ⟨rfl,rfl⟩

end QINilpotent.PaperII.Detection
