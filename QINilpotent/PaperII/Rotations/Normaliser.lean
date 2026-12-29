module

public import QINilpotent.PaperII.Rotations.Eigen

/-! Paper II §12. Record the infinitesimal action of the skew
normaliser on the long space. Its kernel is the skew centraliser. -/
@[expose] public section
namespace QINilpotent.PaperII.Rotations
open Module
open scoped RealInnerProductSpace InnerProduct

variable {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    {A B : Module.End ℝ U} {u v w : U}
    {Z : Type*} [AddCommGroup Z] [Module ℝ Z] [FiniteDimensional ℝ Z]
    {a b z : Z} {L : Module.End ℝ Z}
variable (s : System U Z)

structure System.Acts (A : Module.End ℝ U) (L : Module.End ℝ Z) : Prop where
  short : A ∈ s.short.skew
  long : L ∈ s.long.skew
  action : ∀ z, A * s.J z - s.J z * A = s.J (L z)

variable {s}

theorem System.Acts.add {M : Module.End ℝ Z} (h : s.Acts A L) (k : s.Acts B M) :
    s.Acts (A + B) (L + M) := by
  refine ⟨s.short.skew.add_mem h.short k.short,s.long.skew.add_mem h.long k.long,fun z => ?_⟩
  rw [add_mul,mul_add,add_sub_add_comm,h.action,k.action,LinearMap.add_apply,map_add]

theorem System.Acts.smul (h : s.Acts A L) (r : ℝ) : s.Acts (r • A) (r • L) := by
  refine ⟨s.short.skew.smul_mem r h.short,s.long.skew.smul_mem r h.long,fun z => ?_⟩
  rw [smul_mul_assoc,mul_smul_comm,← smul_sub,h.action,LinearMap.smul_apply,map_smul]

variable (s)

theorem System.zero : s.Acts 0 0 :=
  ⟨s.short.skew.zero_mem,s.long.skew.zero_mem,by simp⟩

def System.normaliser : Submodule ℝ (Module.End ℝ U) where
  carrier := {A | ∃ L, s.Acts A L}
  zero_mem' := ⟨0,s.zero⟩
  add_mem' := by
    rintro A B ⟨L,h⟩ ⟨M,k⟩
    exact ⟨_,h.add k⟩
  smul_mem' := by
    rintro r A ⟨L,h⟩
    exact ⟨_,h.smul r⟩

def System.central : Submodule ℝ (Module.End ℝ U) where
  carrier := {A | s.Acts A 0}
  zero_mem' := s.zero
  add_mem' := by
    intro A B h k
    simpa using System.Acts.add (L := 0) (M := 0) (s := s) (A := A) (B := B) h k
  smul_mem' := by
    intro r A h
    simpa using System.Acts.smul (L := 0) (s := s) (A := A) h r

theorem System.central_iff :
    A ∈ s.central ↔ A ∈ s.short.skew ∧ ∀ z, Commute A (s.J z) := by
  change s.Acts A 0 ↔ _
  constructor
  · intro h
    exact ⟨h.short,fun z => sub_eq_zero.mp (by rw [h.action,LinearMap.zero_apply,map_zero])⟩
  · rintro ⟨a,c⟩
    exact ⟨a,s.long.skew.zero_mem,fun z => by rw [(c z).eq,sub_self]; simp⟩

theorem System.central_le : s.central ≤ s.normaliser := fun _ h => ⟨0,h⟩

end QINilpotent.PaperII.Rotations
