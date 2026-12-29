module

public import QINilpotent.PaperII.FiniteType.Evaluation

/-! Paper I §3, le:char. Positive formal degrees need not agree with
one another or with the dilation exponents. The fibre argument of
Paper II is unchanged. Only the descent in degree uses positivity. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Module PaperII


open PaperII.FiniteType

variable {ι κ M : Type*} [AddCommGroup M] [Module ℂ M]
    {p : Weights M} {X : ι → End ℂ M} {Y : κ → End ℂ M}

/-- Each operator raises the grading by its own positive integer. -/
def Positive (p : Weights M) (X : ι → End ℂ M) : Prop :=
  ∀ j, ∃ d, 0 < d ∧ p.raises d (X j)

theorem Positive.gradedImages (h : Positive p Y) : Stable p.part (FiniteType.images Y) := by
  intro n
  suffices inc : FiniteType.images Y ≤ (FiniteType.images Y).comap (p.part n) from
    fun _ hx => inc hx
  apply Submodule.span_le.mpr
  rintro _ ⟨j,x,rfl⟩
  obtain ⟨_,_,h⟩ := h j
  rw [SetLike.mem_coe,Submodule.mem_comap,h]
  split
  · exact mem_images _ _ _
  · exact Submodule.zero_mem _

theorem raises_quotient {N : Submodule ℂ M} (h : Stable p.part N)
    (s : Stable X N) {d : ℕ} {j : ι} (hx : p.raises d (X j)) :
    (p.quotient h).raises d (s.quotient j) := by
  intro n y
  obtain ⟨x,rfl⟩ := N.mkQ_surjective y
  change N.mkQ (p.part n (X j x)) = if d ≤ n then N.mkQ (X j (p.part (n-d) x)) else 0
  rw [hx]
  split <;> simp

theorem Positive.quotient (hx : Positive p X) {N : Submodule ℂ M}
    (h : Stable p.part N) (s : Stable X N) :
    Positive (p.quotient h) s.quotient := by
  intro j
  obtain ⟨d,hd,hj⟩ := hx j
  exact ⟨d,hd,raises_quotient h s hj⟩

theorem Positive.brackets (h : Positive p X) (n : ℕ) : Positive p (nested X n) := by
  induction n with
  | zero => exact fun w => h (w 0)
  | succ n ih =>
    intro w
    obtain ⟨a,ha,sa⟩ := h (w 0)
    obtain ⟨b,hb,sb⟩ := ih (Fin.tail w)
    exact ⟨a+b,by omega,sa.bracket sb⟩

theorem Positive.descend (hy : Positive p Y) {S : Submodule ℂ M}
    (hS : Stable Y S) (n : ℕ) (ih : ∀ k < n, ∀ x, p.part k x ∈ S) :
    images Y ≤ S.comap (p.part n) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨j,x,rfl⟩
  obtain ⟨d,hd,s⟩ := hy j
  rw [SetLike.mem_coe,Submodule.mem_comap,s]
  split
  · exact hS j _ (ih _ (by omega) x)
  · exact S.zero_mem

/-- A homogeneous lift generates over the operators whose images
were divided out. Centrality is not required for this step. -/
theorem Positive.generate (hy : Positive p Y)
    [FiniteDimensional ℂ (M ⧸ images Y)] : generated Y := by
  let N := images Y
  obtain ⟨s,hs,gen⟩ := Submodule.fg_def.mp (Module.Finite.fg_top (R := ℂ) (M := M ⧸ N))
  choose lift hl using N.mkQ_surjective
  let points := ⋃ y ∈ s, Set.range fun k => p.part k (lift y)
  refine ⟨points,hs.biUnion (fun y _ => p.finite_parts (lift y)),?_⟩
  intro S inc hS
  have parts (n : ℕ) (x : M) : p.part n x ∈ S := by
    induction n using Nat.strong_induction_on generalizing x with
    | ind n ih =>
      let U := S.comap (p.part n)
      have cover : (⊤ : Submodule ℂ (M ⧸ N)) ≤ U.map N.mkQ := by
        rw [← gen]
        apply Submodule.span_le.mpr
        intro y ymem
        exact ⟨lift y,inc (Set.mem_iUnion₂.mpr ⟨y,ymem,n,rfl⟩),hl y⟩
      obtain ⟨y,hy',eq⟩ := cover (show N.mkQ x ∈ ⊤ from Submodule.mem_top)
      have mem : x-y ∈ N := by
        rw [← N.ker_mkQ,LinearMap.mem_ker,map_sub,eq,sub_self]
      have sub : x-y ∈ U := hy.descend hS n ih mem
      simpa only [sub_add_cancel] using! U.add_mem sub hy'
  apply top_unique
  intro x _
  obtain ⟨n,_,sum⟩ := p.decompose x
  rw [← sum]
  exact S.sum_mem (fun k _ => parts k x)

theorem Positive.finite [Finite ι] (hx : Positive p X) (n : ℕ) (step : central X n)
    (gen : generated X) (test : onlyZero X) : FiniteDimensional ℂ M := by
  induction n generalizing M with
  | zero => exact finite_of_scalar_test step.abelian step.abelian gen.finite test.scalar
  | succ n ih =>
    have hy := hx.brackets (n+1)
    have stable := images_stable step
    have := ih (hx.quotient hy.gradedImages stable) step.quotient
      (gen.quotient stable) (test.quotient stable)
    exact finite_of_scalar_test step step.pair hy.generate.finite (bracket_scalar X n)

/-- A word raises degree by at least its length. -/
theorem Positive.word_degree (hx : Positive p X) (w : List ι) :
    ∃ d, w.length ≤ d ∧ p.raises d (word X w) := by
  induction w with
  | nil => exact ⟨0,le_rfl,fun _ _ => by simp [word_nil]⟩
  | cons i w ih =>
    obtain ⟨a,ha,sa⟩ := hx i
    obtain ⟨b,hb,sb⟩ := ih
    exact ⟨a+b,by rw [List.length_cons]; omega,sa.mul sb⟩

theorem Positive.bound [Finite ι] (hx : Positive p X) (n : ℕ) (step : central X n)
    (gen : generated X) (test : onlyZero X) :
    ∃ d, ∀ w : List ι, d ≤ w.length → word X w = 0 := by
  have := hx.finite n step gen test
  obtain ⟨d,hd⟩ := p.uniform_bound
  refine ⟨d,fun w hw => LinearMap.ext fun x => p.ext_zero fun n => ?_⟩
  obtain ⟨k,hk,h⟩ := hx.word_degree w
  rcases lt_or_ge n k with h'|h'
  · rw [h,ite_eq_right h'.not_ge]
  · exact hd n (by omega) _

end QINilpotent.PaperI.Estimates
