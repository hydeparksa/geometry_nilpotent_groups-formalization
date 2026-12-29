module

public import QINilpotent.PaperII.SymbolCohomologyChains.Exterior

/-! Cocycles modulo exact forms on the ideal. Cochains are written using arbitrary ambient extensions. -/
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

noncomputable abbrev Cochain (L : Type*) [NormedAddCommGroup L] [NormedSpace ℝ L] (n : ℕ) :=
  Dual ℂ (Vec (Chain L n))

noncomputable abbrev cocycles (H : Stratified e D i c) (ρ : Dual ℂ (Vec V)) (n q : ℕ) :=
  (boundariesC H ρ n q).dualAnnihilator

noncomputable abbrev coboundaries (H : Stratified e D i c) (ρ : Dual ℂ (Vec V)) (n q : ℕ) :=
  (cyclesC H ρ n q).dualAnnihilator.comap (cocycles H ρ n q).subtype

/-- Exterior degree `n+1` and Carnot degree `q`. Taking `ρ = 0` gives the ambient cohomology. -/
noncomputable abbrev Classes (H : Stratified e D i c) (ρ : Dual ℂ (Vec V)) (n q : ℕ) :=
  (cocycles H ρ n q) ⧸ (coboundaries H ρ n q)

noncomputable abbrev cls (H : Stratified e D i c) (ρ : Dual ℂ (Vec V)) (n q : ℕ) :=
  (coboundaries H ρ n q).mkQ

omit [FiniteDimensional ℝ V]

theorem closed_iff {l : Cochain L (n+1)} :
    l ∈ cocycles H ρ n q ↔ ∀ B ∈ domain H ρ (n+1) q, l (bd H (n+1) B) = 0 := by
  rw [cocycles,Submodule.mem_dualAnnihilator]
  exact ⟨fun h B t => h _ ⟨B,t,rfl⟩,by rintro h _ ⟨B,t,rfl⟩;exact h B t⟩

theorem exact_iff (l : cocycles H ρ n q) :
    l ∈ coboundaries H ρ n q ↔ ∀ B ∈ cyclesC H ρ n q, l.val B = 0 :=
  Submodule.mem_dualAnnihilator _

theorem zero_iff (l : cocycles H ρ n q) :
    cls H ρ n q l = 0 ↔ ∀ B ∈ cyclesC H ρ n q, l.val B = 0 :=
  (Submodule.Quotient.mk_eq_zero _).trans (exact_iff l)

theorem nonzero_iff (l : cocycles H ρ n q) :
    cls H ρ n q l ≠ 0 ↔ ∃ B ∈ cyclesC H ρ n q, l.val B ≠ 0 := by
  rw [ne_eq,zero_iff]
  push Not
  rfl

theorem equal_iff (l s : cocycles H ρ n q) :
    cls H ρ n q l = cls H ρ n q s ↔ ∀ B ∈ cyclesC H ρ n q, l.val B = s.val B := by
  rw [← sub_eq_zero,← map_sub,zero_iff]
  simp only [Submodule.coe_sub,LinearMap.sub_apply,sub_eq_zero]

theorem primitive_iff (l : cocycles H ρ n q) :
    cls H ρ n q l = 0 ↔ ∃ f : Cochain L n, ∀ B ∈ domain H ρ n q,
      l.val B = f (bd H n B) := by
  rw [zero_iff]
  constructor
  · intro a
    let j := (domain H ρ n q).subtype
    have d : ((bd H n).comp j).ker ≤ (l.val.comp j).ker :=
      fun B t => a _ ⟨B.property,t⟩
    obtain ⟨f,v⟩ := SymbolTest.factor d
    exact ⟨f,fun B t => (v ⟨B,t⟩).symm⟩
  rintro ⟨f,a⟩ B b
  rw [a B b.1,(in_cycles.mp b).2,map_zero]

end SymbolComplex.Cohom

end QINilpotent.PaperII
