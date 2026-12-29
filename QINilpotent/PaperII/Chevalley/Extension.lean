module

public import QINilpotent.PaperII.Chevalley.Graph

/-! Finite presentation in the form needed here. A representation extends as soon as the simple commutators hold. -/
@[expose] public section
namespace QINilpotent.PaperII.Serre
open Module Set LieAlgebra

variable {K ι L M N : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [LieRing M] [LieAlgebra K M] [LieRing N] [LieAlgebra K N]
    [DecidableEq ι] {A : Datum ι} {d e : ι → ℤ} {i j : ι} {x y : L}
namespace Chevalley
variable (s : Chevalley K A L)
variable (t : Chevalley K A M)

structure Matches (f : L →ₗ⁅K⁆ M) : Prop where
  x : ∀ i, f (s.X i) = t.X i
  y : ∀ i, f (s.Y i) = t.Y i

theorem Matches.h {s : Chevalley K A L} {t : Chevalley K A M} {f : L →ₗ⁅K⁆ M}
    (m : s.Matches t f) (i : ι) : f (s.H i) = t.H i := by
  have a := f.map_lie (s.X i) (s.Y i)
  rwa [s.xy,ite_eq_left rfl,m.x,m.y,t.xy,ite_eq_left rfl] at a

theorem graph_extension (g : s.generated = ⊤) (inj : Function.Injective (s.first t)) :
    ∃ f : L →ₗ⁅K⁆ M, s.Matches t f := by
  let e := LieEquiv.ofBijective (s.first t) ⟨inj,s.first_onto t g⟩
  let f := (s.second t).comp e.symm.toLieHom
  have a : ∀ z : s.graph t, f (s.first t z) = s.second t z := by
    intro z
    change s.second t (e.symm (e z)) = s.second t z
    rw [e.symm_apply_apply]
  exact ⟨f,fun i => a ⟨_,(s.pair t).X_mem i⟩,fun i => a ⟨_,(s.pair t).Y_mem i⟩⟩

theorem finite_extension [Fintype ι] [CharZero K] [FiniteDimensional K L] [FiniteDimensional K M]
    (p : PositiveDatum A) (h : LinearIndependent K s.H) (g : s.generated = ⊤) :
    ∃ f : L →ₗ⁅K⁆ M, s.Matches t f :=
  s.graph_extension t g (s.first_injective t p h)

theorem induction (g : s.generated = ⊤) (P : L → Prop)
    (a : ∀ i, P (s.X i)) (b : ∀ i, P (s.Y i))
    (z : P 0) (add : ∀ x y, P x → P y → P (x+y))
    (smul : ∀ t : K, ∀ x, P x → P (t • x))
    (bracket : ∀ x y, P x → P y → P ⁅x,y⁆) (x : L) : P x := by
  have m : x ∈ s.generated := by rw [g]; trivial
  refine LieSubalgebra.lieSpan_induction K (p := fun v _ => P v) ?_ z
    (fun u v _ _ => add u v) (fun t u _ => smul t u) (fun u v _ _ => bracket u v) m
  rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
  · exact a i
  exact b i

theorem unique (g : s.generated = ⊤) {f k : L →ₗ⁅K⁆ M} (h : s.Matches t f)
    (m : s.Matches t k) : f = k := by
  apply LieHom.ext
  exact s.induction g (fun z => f z = k z)
    (fun i => (h.x i).trans (m.x i).symm) (fun i => (h.y i).trans (m.y i).symm)
    (by simp) (fun _ _ b c => by rw [map_add,map_add,b,c])
    (fun _ _ b => by rw [map_smul,map_smul,b])
    (fun _ _ b c => by rw [f.map_lie,k.map_lie,b,c])

end Chevalley

end QINilpotent.PaperII.Serre
