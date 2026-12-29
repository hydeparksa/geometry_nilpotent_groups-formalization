module

public import QINilpotent.PaperII.SymbolCohomologyQuotient.Tests
public import QINilpotent.PaperII.SymbolCohomologyChains.Decomposition

/-! All Carnot degrees at once on the codimension-one ideal. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolComplex.Cohom
open SymbolTest Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped TensorProduct ComplexConjugate RealInnerProductSpace InnerProduct ContDiff

universe uv
variable {G L : Type*} {V : Type uv} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {n j k q : ℕ}
    {α : Dual ℂ (Vec L)} {ρ : Dual ℂ (Vec V)} {x y : Vec L} {u : Vec V}
    {B : Vec (Chain L (n+1))} {C : Vec (Chain L (n+2))} {Z : Vec (Chain L n)}

namespace Total

noncomputable abbrev cycles (H : Stratified e D i c) (ρ : Dual ℂ (Vec V)) (n : ℕ) :=
  (capMap H ρ n).ker ⊓ (bd H n).ker

noncomputable abbrev boundaries (H : Stratified e D i c) (ρ : Dual ℂ (Vec V)) (n : ℕ) :=
  (capMap H ρ (n+1)).ker.map (bd H (n+1))

noncomputable abbrev closed (H : Stratified e D i c) (ρ : Dual ℂ (Vec V)) (n : ℕ) :=
  (boundaries H ρ n).dualAnnihilator

noncomputable abbrev exacts (H : Stratified e D i c) (ρ : Dual ℂ (Vec V)) (n : ℕ) :=
  (cycles H ρ n).dualAnnihilator.comap (closed H ρ n).subtype

noncomputable abbrev Cohomology (H : Stratified e D i c) (ρ : Dual ℂ (Vec V)) (n : ℕ) :=
  (closed H ρ n) ⧸ (exacts H ρ n)

noncomputable abbrev classOf (H : Stratified e D i c) (ρ : Dual ℂ (Vec V)) (n : ℕ) :=
  (exacts H ρ n).mkQ

theorem boundaries_le_cycles (H : Stratified e D i c) (ρ : Dual ℂ (Vec V)) (n : ℕ) :
    boundaries H ρ n ≤ cycles H ρ n := by
  rintro _ ⟨C,m,rfl⟩
  have t := con_bd H ρ C
  rw [show con _ _ C = 0 from m,map_zero,add_zero] at t
  exact ⟨t,bd_bd H C⟩

omit [FiniteDimensional ℝ V]

theorem closed_iff {l : Cochain L (n+1)} :
    l ∈ closed H ρ n ↔ ∀ B ∈ (capMap H ρ (n+1)).ker, l (bd H (n+1) B) = 0 := by
  rw [closed,Submodule.mem_dualAnnihilator]
  exact ⟨fun h B t => h _ ⟨B,t,rfl⟩,by rintro h _ ⟨B,t,rfl⟩;exact h B t⟩

theorem exacts_iff (l : closed H ρ n) :
    l ∈ exacts H ρ n ↔ ∀ B ∈ cycles H ρ n, l.val B = 0 :=
  Submodule.mem_dualAnnihilator _

theorem zero_iff (l : closed H ρ n) :
    classOf H ρ n l = 0 ↔ ∀ B ∈ cycles H ρ n, l.val B = 0 :=
  (Submodule.Quotient.mk_eq_zero _).trans (exacts_iff l)

theorem primitive_iff (l : closed H ρ n) :
    classOf H ρ n l = 0 ↔ ∃ f : Cochain L n, ∀ B ∈ (capMap H ρ n).ker,
      l.val B = f (bd H n B) := by
  rw [zero_iff]
  constructor
  · intro a
    let j := (capMap H ρ n).ker.subtype
    have d : ((bd H n).comp j).ker ≤ (l.val.comp j).ker :=
      fun B t => a _ ⟨B.property,t⟩
    obtain ⟨f,v⟩ := SymbolTest.factor d
    exact ⟨f,fun B t => (v ⟨B,t⟩).symm⟩
  rintro ⟨f,a⟩ B b
  rw [a B b.1,LinearMap.mem_ker.mp b.2,map_zero]

theorem cycles_sub (m : B ∈ cyclesC H ρ n q) : B ∈ cycles H ρ n := ⟨m.1.2,m.2⟩

theorem boundaries_sub (m : B ∈ boundariesC H ρ n q) : B ∈ boundaries H ρ n := by
  obtain ⟨C,h,rfl⟩ := m
  exact ⟨C,h.2,rfl⟩

end Total

end SymbolComplex.Cohom

end QINilpotent.PaperII
