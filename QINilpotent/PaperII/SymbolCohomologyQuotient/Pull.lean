module

public import QINilpotent.PaperII.SymbolCohomologyQuotient.Basic

/-! Linear maps on cohomology induced by maps of chains preserving cycles and boundaries. -/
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
variable {η : Dual ℂ (Vec V)} {m r : ℕ} {l s : Cochain L (n+1)}


structure Pull (H : Stratified e D i c) (ρ : Dual ℂ (Vec V)) (n q : ℕ)
    (η : Dual ℂ (Vec V)) (m r : ℕ) where
  map : Vec (Chain L (m+1)) →ₗ[ℂ] Vec (Chain L (n+1))
  cycles : ∀ ⦃B⦄, B ∈ cyclesC H η m r → map B ∈ cyclesC H ρ n q
  boundaries : ∀ ⦃B⦄, B ∈ boundariesC H η m r → map B ∈ boundariesC H ρ n q

namespace Pull

noncomputable def closed (f : Pull H ρ n q η m r) :
    cocycles H ρ n q →ₗ[ℂ] cocycles H η m r :=
  f.map.dualMap.restrict (fun _ a => (Submodule.mem_dualAnnihilator _).mpr
    fun _ b => (Submodule.mem_dualAnnihilator _).mp a _ (f.boundaries b))

omit [FiniteDimensional ℝ V] in
theorem closed_apply (f : Pull H ρ n q η m r) (l : cocycles H ρ n q)
    (B : Vec (Chain L (m+1))) : (f.closed l).val B = l.val (f.map B) := rfl

noncomputable def cohom (f : Pull H ρ n q η m r) :
    Classes H ρ n q →ₗ[ℂ] Classes H η m r :=
  (coboundaries H ρ n q).mapQ (coboundaries H η m r) f.closed
    (fun l a => (exact_iff _).mpr fun _ b => (exact_iff l).mp a _ (f.cycles b))

omit [FiniteDimensional ℝ V]

theorem on_class (f : Pull H ρ n q η m r) (l : cocycles H ρ n q) :
    f.cohom (cls H ρ n q l) = cls H η m r (f.closed l) := rfl

theorem on_zero (f : Pull H ρ n q η m r) (l : cocycles H ρ n q) :
    f.cohom (cls H ρ n q l) = 0 ↔ ∀ B ∈ cyclesC H η m r, l.val (f.map B) = 0 :=
  zero_iff (f.closed l)

theorem on_nonzero (f : Pull H ρ n q η m r) (l : cocycles H ρ n q) :
    f.cohom (cls H ρ n q l) ≠ 0 ↔ ∃ B ∈ cyclesC H η m r, l.val (f.map B) ≠ 0 :=
  nonzero_iff (f.closed l)

end Pull

noncomputable def restrictMap (H : Stratified e D i c) (ρ : Dual ℂ (Vec V)) (n q : ℕ) :
    Pull H 0 n q ρ n q :=
  ⟨LinearMap.id,fun _ => cycles_sub,fun _ => boundaries_sub⟩

noncomputable abbrev restriction (H : Stratified e D i c) (ρ : Dual ℂ (Vec V)) (n q : ℕ) :=
  (restrictMap H ρ n q).cohom

noncomputable def wedgeMap (H : Stratified e D i c) (ρ : Dual ℂ (Vec V)) (n q : ℕ) :
    Pull H ρ n q 0 (n+1) (q+1) :=
  ⟨capMap H ρ (n+1),fun _ => cap_cycles ρ,fun _ => cap_boundaries ρ⟩

noncomputable abbrev wedgeBy (H : Stratified e D i c) (ρ : Dual ℂ (Vec V)) (n q : ℕ) :=
  (wedgeMap H ρ n q).cohom

noncomputable abbrev product (H : Stratified e D i c) (ρ : Dual ℂ (Vec V)) (n q : ℕ) :=
  (wedgeBy H ρ n q).comp (restriction H ρ n q)

end SymbolComplex.Cohom

end QINilpotent.PaperII
