module

public import QINilpotent.PaperII.VectorModel.Natural

/-! The two blocks form the required alternating pair. Non-degeneracy reduces to that on skew matrices and the diagonal form. -/
@[expose] public section
namespace QINilpotent.PaperII.OrthogonalModel
open Module Set LieAlgebra
open Matrix

variable {K I : Type*} [Field K] [DecidableEq I]
    {i j k l : I} {X Y Z : Matrix I I K}
attribute [local instance 100] LieRing.ofAssociativeRing
variable {a b : I → K} {s : Signs K I}
variable [Fintype I]
namespace Signs
variable (s)

theorem block_simple (d : 3 ≤ Fintype.card I) (N : Submodule K (Ambient K I))
    (m : N ≤ s.block.range)
    (t : ∀ X ∈ s.skews.map pad, ∀ Y ∈ N, ⁅X,Y⁆ ∈ N) (b : N ≠ ⊥) : s.block.range ≤ N := by
  obtain ⟨Y,h,n⟩ := (Submodule.ne_bot_iff _).mp b
  obtain ⟨a,rfl⟩ := m h
  have g : N.comap s.block = ⊤ := by
    refine s.natural d _ ?_ (a := a) h (fun e => n (by rw [e,map_zero]))
    intro X k v l
    change s.block (X *ᵥ v) ∈ N
    rw [← s.pad_block k]
    exact t _ ⟨X,k,rfl⟩ _ l
  rintro _ ⟨v,rfl⟩
  exact (show v ∈ N.comap s.block by rw [g]; trivial)

variable [CharZero K]

theorem pad_regular : ((pairing K _).restrict (s.skews.map pad)).Nondegenerate := by
  apply pairing_regular
  rintro _ ⟨X,m,rfl⟩ h
  have z : (⟨X,m⟩ : s.skews) = 0 := by
    apply s.skew_regular.2
    intro Y
    exact (pairing_pad Y.val X).symm.trans (h _ ⟨Y.val,Y.property,rfl⟩)
  rw [show X = 0 from congrArg Subtype.val z,map_zero]

theorem block_regular : ((pairing K _).restrict s.block.range).Nondegenerate := by
  apply pairing_regular
  rintro _ ⟨a,rfl⟩ h
  have z : a = 0 := by
    funext i
    have e := h _ ⟨Pi.single i (1:K),rfl⟩
    rw [block_pairing,form_symm,form,dotProduct_single_one] at e
    have f : s.ε i * a i = 0 := (mul_eq_zero.mp e).resolve_left (neg_ne_zero.mpr two_ne_zero)
    exact (mul_eq_zero.mp f).resolve_left (left_ne_zero_of_mul_eq_one (s.sq i))
  rw [z,map_zero]

def vector (d : 3 ≤ Fintype.card I) : PeriodicModel.Pair K (Ambient K I) where
  k := s.skews.map pad
  P := s.block.range
  kk := by
    rintro _ _ ⟨X,h,rfl⟩ ⟨Y,k,rfl⟩
    exact ⟨⁅X,Y⁆,s.kk h k,embed.map_lie X Y⟩
  kp := by
    rintro _ _ ⟨X,h,rfl⟩ ⟨a,rfl⟩
    exact ⟨_,(s.pad_block h a).symm⟩
  pp := by
    rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨_,s.wedge_skew a b,(s.block_block a b).symm⟩
  simple := s.block_simple d
  T := pairing K _
  symm := pairing_symm
  inv := pairing_inv
  orthogonal := by
    rintro _ _ ⟨X,_,rfl⟩ ⟨a,rfl⟩
    exact s.pad_pairing X a
  regularK := s.pad_regular
  regularP := s.block_regular

theorem block_brackets (N : Submodule K (Ambient K I))
    (h : ∀ X ∈ s.block.range, ∀ Y ∈ s.block.range, ⁅X,Y⁆ ∈ N) : s.skews.map pad ≤ N := by
  apply Submodule.map_le_iff_le_comap.mpr
  apply s.rot_span
  intro i j
  have e := h _ ⟨Pi.single j 1,rfl⟩ _ ⟨Pi.single i 1,rfl⟩
  rwa [block_block,wedge_unit,map_smul,N.smul_mem_iff (left_ne_zero_of_mul_eq_one (s.sq j))] at e

end Signs

end QINilpotent.PaperII.OrthogonalModel
