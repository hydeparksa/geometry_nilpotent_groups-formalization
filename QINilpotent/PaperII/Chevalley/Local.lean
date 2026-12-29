module

public import QINilpotent.PaperII.Chevalley.Intertwine

/-! The finite presentation applies to a sum of stable finite-dimensional subspaces. -/
@[expose] public section
namespace QINilpotent.PaperII.Serre
open Module Set LieAlgebra

variable {K ι L M N : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [LieRing M] [LieAlgebra K M] [LieRing N] [LieAlgebra K N]
    [DecidableEq ι] {A : Datum ι} {d e : ι → ℤ} {i j : ι} {x y : L}
variable {W : Type*} [AddCommGroup W] [Module K W]
attribute [local instance 100] LieRing.ofAssociativeRing
namespace Chevalley
variable (s : Chevalley K A L) (t : Chevalley K A (End K W)) {P : Submodule K W}

theorem compare_restriction (m : t.Stable P) {ρ : L →ₗ⁅K⁆ End K P}
    (b : s.Matches (t.restrict m) ρ) {z : L × End K W} (h : z ∈ s.graph t) (u : P) :
    z.2 u = (ρ z.1 u).val := by
  apply s.graph_intertwine t ρ P.subtype _ _ h u
  · intro i v
    rw [b.x]; rfl
  · intro i v
    rw [b.y]; rfl

theorem local_extension [Fintype ι] [CharZero K] [FiniteDimensional K L]
    (p : PositiveDatum A) (h : LinearIndependent K s.H) (g : s.generated = ⊤)
    {J : Type*} (D : J → Submodule K W)
    (fd : ∀ j, FiniteDimensional K (D j)) (st : ∀ j, t.Stable (D j))
    (total : (⨆ j, D j) = ⊤) :
    ∃ f : L →ₗ⁅K⁆ End K W, s.Matches t f := by
  refine s.graph_extension t g ?_
  intro x y he
  apply Subtype.ext
  apply Prod.ext (show x.val.1 = y.val.1 from he)
  apply LinearMap.ext
  intro u
  refine Submodule.iSup_induction D (motive := fun z => x.val.2 z = y.val.2 z)
    (by rw [total]; trivial) ?_ (by simp) ?_
  · intro j z m
    have := fd j
    obtain ⟨ρ,b⟩ := s.finite_extension (t.restrict (st j)) p h g
    change x.val.1 = y.val.1 at he
    exact (s.compare_restriction t (st j) b x.property ⟨z,m⟩).trans
      ((congrArg (fun a => (ρ a ⟨z,m⟩).val) he).trans
        (s.compare_restriction t (st j) b y.property ⟨z,m⟩).symm)
  · intro a b ha hb
    rw [map_add,map_add,ha,hb]

theorem invariant {ρ : L →ₗ⁅K⁆ End K W} (g : s.generated = ⊤) (h : s.Matches t ρ)
    (m : t.Stable P) (x : L) : ∀ u ∈ P, ρ x u ∈ P := by
  refine s.induction g (fun z => ∀ u ∈ P, ρ z u ∈ P) ?_ ?_ ?_ ?_ ?_ ?_ x
  · intro i
    rw [h.x]; exact m.x i
  · intro i
    rw [h.y]; exact m.y i
  · intro u _
    rw [map_zero]; exact P.zero_mem
  · intro a b ha hb u k
    rw [map_add]; exact P.add_mem (ha u k) (hb u k)
  · intro r a ha u k
    rw [map_smul]; exact P.smul_mem r (ha u k)
  · intro a b ha hb u k
    rw [ρ.map_lie,Ring.lie_def]
    exact P.sub_mem (ha _ (hb u k)) (hb _ (ha u k))

end Chevalley

end QINilpotent.PaperII.Serre
