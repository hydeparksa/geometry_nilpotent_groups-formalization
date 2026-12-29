module

public import QINilpotent.PaperI.ConePowers.Power

/-! The diagonal Hessian need only be read by the commutators. This is the character criterion for the equal-weight block. -/
@[expose] public section
namespace QINilpotent.PaperI.Cones
open Module Set
open PaperII PaperII.FiniteType

variable {M ι κ : Type*} [AddCommGroup M] [Module ℂ M]
    {A B : End ℂ M} {x y : M} {X : ι → End ℂ M} {d : ℕ}
    {u : κ → M}

def silentRows (ι κ : Type*) : Submodule ℂ (Row ι κ) where
  carrier := {r | (rowWeights (0 : κ → ℕ)).pure 2 r ∧ ∀ c a, symbol c a r = 0}
  zero_mem' := ⟨.zero _ _,fun _ _ => map_zero _⟩
  add_mem' := fun p q => ⟨p.1.add q.1,fun c a => by rw [map_add,p.2 c a,q.2 c a,zero_add]⟩
  smul_mem' := fun z _ p => ⟨p.1.smul z,fun c a => by rw [map_smul,p.2 c a,smul_zero]⟩

theorem comm_row (i j : ι) (a : κ) :
    term [i,j] a - term [j,i] a ∈ silentRows ι κ := by
  refine ⟨(pure_term 0 [i,j] a).sub (pure_term 0 [j,i] a),fun c b => ?_⟩
  simp [symbol_term,mul_comm]

variable [Module ℝ M] [IsScalarTower ℝ ℂ M]

def ReadsSquares (X : ι → End ℂ M) (u : κ → M) :=
  ∀ l : Dual ℝ M, (∀ i j a, l (X i (X j (u a)) - X j (X i (u a))) = 0) →
    ∀ i a, l (X i (X i (u a))) = 0

theorem ReadsSquares.represent (h : ReadsSquares X u) (i : ι) (a : κ) :
    ∃ r ∈ silentRows ι κ, evaluate X u r = X i (X i (u a)) := by
  let U := ((silentRows ι κ).map (evaluate X u)).restrictScalars ℝ
  suffices X i (X i (u a)) ∈ U from this
  by_contra n
  obtain ⟨l,m,k⟩ := Submodule.exists_le_ker_of_notMem n
  apply m
  apply h
  intro j b c
  apply k
  refine ⟨_,comm_row j b c,?_⟩
  rw [map_sub,evaluate_term,evaluate_term]
  rfl

theorem ReadsSquares.kills [Finite ι] [Finite κ] (h : ReadsSquares X u) (step : central X d) :
    ∃ m, ∀ a, killed X m (u a) := by
  let S := {r : Row ι κ | (rowWeights (0 : κ → ℕ)).pure 2 r ∧ evaluate X u r = 0}
  have hom : homogeneous (0 : κ → ℕ) S := fun _ q => ⟨2,q.1⟩
  have inj : injectiveSymbols S := by
    intro c n b sol
    obtain ⟨i,p⟩ := Function.ne_iff.mp n
    change c i ≠ 0 at p
    funext a
    obtain ⟨r,m,e⟩ := h.represent i a
    have q : term [i,i] a - r ∈ S := by
      refine ⟨(pure_term 0 [i,i] a).sub m.1,?_⟩
      rw [map_sub,evaluate_term,e]
      exact sub_self _
    have z := sol _ q
    rw [map_sub,m.2 c b,sub_zero,symbol_term] at z
    simpa [p] using z
  obtain ⟨m,hm⟩ := left_identities d hom inj
  exact ⟨m,fun a w b => hm.vanish step (fun _ q => q.2) w b.ge a⟩

end QINilpotent.PaperI.Cones
