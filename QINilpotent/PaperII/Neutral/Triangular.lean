module

public import QINilpotent.PaperII.Neutral.Boundary

/-! A positive frame in increasing order of Carnot degree. -/
@[expose] public section
namespace QINilpotent.PaperII.Neutral
open Module Forms Homology
open scoped ContDiff

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [FiniteDimensional ℝ L] {m n s : ℕ} {x y : L} {M N P : Submodule ℝ L}
    {C : Chain L n} {u : Fin n → L} {p : Fin s → L}
    {G V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}

structure Triangular (e : ExpChart G L) (N : Submodule ℝ L) (p : Fin s → L) : Prop where
  pos : ∀ j k, e.ad (p j) (p k) ∈ Submodule.span ℝ (p '' {a | j < a ∧ k < a})
  mixed : ∀ j y, y ∈ N → e.ad (p j) y ∈ Submodule.span ℝ (p '' {a | j < a})

omit [FiniteDimensional ℝ L]

theorem Triangular.tail {p : Fin (s+1) → L} (h : Triangular e N p) :
    Triangular e N (Fin.tail p) := by
  constructor
  · intro j k
    refine Submodule.span_mono ?_ (h.pos j.succ k.succ)
    rintro _ ⟨a,⟨ha,hb⟩,rfl⟩
    cases a using Fin.cases with
    | zero => exact (Fin.not_lt_zero _ ha).elim
    | succ a => exact ⟨a,⟨Fin.succ_lt_succ_iff.mp ha,Fin.succ_lt_succ_iff.mp hb⟩,rfl⟩
  · intro j y hy
    refine Submodule.span_mono ?_ (h.mixed j.succ y hy)
    rintro _ ⟨a,ha,rfl⟩
    cases a using Fin.cases with
    | zero => exact (Fin.not_lt_zero _ ha).elim
    | succ a => exact ⟨a,Fin.succ_lt_succ_iff.mp ha,rfl⟩

theorem Triangular.first {p : Fin (s+1) → L} (h : Triangular e N p) (hu : ∀ j, u j ∈ N) :
    absorbs e (p 0) (nest u (Fin.tail p)) := by
  intro i
  let v := Fin.tail p
  by_cases hi : ∃ j : Fin s, i = slot n j
  · obtain ⟨j,rfl⟩ := hi
    rw [nest_slot]
    refine Submodule.span_mono ?_ (h.pos 0 j.succ)
    rintro _ ⟨a,⟨ha,hb⟩,rfl⟩
    cases a using Fin.cases with
    | zero => exact (Fin.not_lt_zero _ ha).elim
    | succ a =>
      exact ⟨slot n a,fun he => (Fin.succ_lt_succ_iff.mp hb).ne' (slot_inj n he),
        nest_slot u v a⟩
  · have hs : p '' {a | 0 < a} ⊆ nest u v '' {i}ᶜ := by
      rintro _ ⟨a,ha,rfl⟩
      cases a using Fin.cases with
      | zero => exact (Fin.not_lt_zero _ ha).elim
      | succ a => exact ⟨slot n a,fun he => hi ⟨a,he.symm⟩,nest_slot u v a⟩
    apply Submodule.span_mono hs
    rcases nest_cases u v i with ⟨j,hj⟩|⟨k,hk⟩
    · rw [hj]
      refine Submodule.span_mono ?_ (h.pos 0 j.succ)
      exact Set.image_mono fun _ ha => ha.1
    · rw [hk]
      exact h.mixed _ _ (hu k)

end QINilpotent.PaperII.Neutral
