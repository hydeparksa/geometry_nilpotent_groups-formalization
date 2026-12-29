module

public import QINilpotent.PaperI.ConePowers.Block
public import QINilpotent.PaperI.FlagInvariant.Conclusion

/-! The lowest weight occurring in an arbitrary vector has a detecting pair of complementary total weight. The prelimit equality selects such a pair without choosing a splitting of that vector. -/
@[expose] public section
namespace QINilpotent.PaperI.Cones
open Module Set
open PaperII PaperII.FiniteType

variable {V Z : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup Z] [Module ℝ Z] {ι : Type*} {t : Triple V Z}
variable (f : Flag.Frame t ι)

theorem supported_test {E : Type*} [AddCommGroup E] [Module ℝ E]
    (e : Basis ι ℝ V) (L : V →ₗ[ℝ] E) {x : V} (h : L x ≠ 0) :
    ∃ i, e.repr x i ≠ 0 ∧ L (e i) ≠ 0 := by
  by_contra! a
  apply h
  have sp : x ∈ Submodule.span ℝ (e '' {i | e.repr x i ≠ 0}) :=
    e.mem_span_image.mpr fun _ m => Finsupp.mem_support_iff.mp m
  suffices Submodule.span ℝ (e '' {i | e.repr x i ≠ 0}) ≤ L.ker from this sp
  apply Submodule.span_le.mpr
  rintro _ ⟨i,m,rfl⟩
  exact a i m

theorem least_test {x : V} {i : ι} (a : f.e.repr x i ≠ 0) (b : f.w i < 1)
    (h : x ∈ f.high (f.w i)) :
    ∃ j k, f.w i + f.w j + f.w k = 2 ∧ t.T x (f.e j) (f.e k) ≠ 0 := by
  have l : f.d.b.val x < 1 := by
    refine lt_of_le_of_ne (f.d.b.top x) fun q => b.ne ?_
    exact f.layer_mem.mp (f.first_le (f.d.top_iff.mp q)) _ a
  obtain ⟨j,k,n,e⟩ := f.witnesses x l
  rw [f.survive e] at n
  obtain ⟨m,u,r⟩ := supported_test f.e ((t.T.flip (f.e j)).flip (f.e k)) (x := x) n
  have g : f.d.b.val (f.e m) + f.θ * (f.d.b.val (f.e j) + f.d.b.val (f.e k)) ≤ 1 :=
    f.d.upper (x := f.e m) (y := f.e j) (z := f.e k) r
  have q : f.d.b.val (f.e m) = f.d.b.val x := le_antisymm (by linarith) (f.fits _ m u)
  have w := le_antisymm (f.weight_mono (q.le.trans (f.fits _ i a))) (f.high_mem.mp h _ u)
  rw [← q] at e
  exact ⟨j,k,by rw [← w]; exact f.keep e,n⟩

end QINilpotent.PaperI.Cones
