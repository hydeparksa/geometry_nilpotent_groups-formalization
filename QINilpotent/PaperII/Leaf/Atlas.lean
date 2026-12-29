module

public import QINilpotent.PaperII.Leaf.Tangent

/-! On the full-rank set a countable family of Lipschitz maps
defined on the target suffices to invert the parametrisation. -/
@[expose] public section
namespace QINilpotent.PaperII.Leaf
open Module Filter Topology Set Metric MeasureTheory NNReal
open MeasureTheory.Measure (IsAddHaarMeasure)
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsAddHaarMeasure μ] {s : Set E}
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W] {f g : E → W} {k l : ℝ≥0}

omit [NormedSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
    [MeasurableSpace E] [BorelSpace E] in
theorem inverse_on (a : AntilipschitzWith l (s.domRestrict f)) :
    ∃ (p : W → E) (k : ℝ≥0), LipschitzWith k p ∧ LeftInvOn p f s := by
  have b : InjOn f s := fun x hx y hy h =>
    congrArg Subtype.val (a.injective (a₁ := ⟨x,hx⟩) (a₂ := ⟨y,hy⟩) h)
  have c := b.leftInvOn_invFunOn
  have u : LipschitzOnWith l (Function.invFunOn f s) (f '' s) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [c hx,c hy]
    exact a.le_mul_dist ⟨x,hx⟩ ⟨y,hy⟩
  obtain ⟨p,hp,e⟩ := u.extend_finite_dimension
  exact ⟨p,_,hp,fun x hx => (e (mem_image_of_mem f hx)).symm.trans (c hx)⟩

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace W] [BorelSpace W] in
theorem atlas (hf : ∀ x ∈ s, DifferentiableAt ℝ f x)
    (hi : ∀ x ∈ s, Function.Injective (fderiv ℝ f x)) :
    ∃ P : ℕ → W → E, (∀ n, ∃ k, LipschitzWith k (P n)) ∧ ∀ x ∈ s, ∃ n, P n (f x) = x := by
  classical
  have h (A : E →L[ℝ] W) : ∃ k : ℝ≥0, 0 < k ∧
      (Function.Injective A → AntilipschitzWith k A) := by
    by_cases m : Function.Injective A
    · obtain ⟨k,hk,h⟩ := A.toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.mpr m)
      exact ⟨k,hk,fun _ => h⟩
    exact ⟨1,one_pos,fun u => (m u).elim⟩
  choose K pos anti using h
  let r (A : E →L[ℝ] W) := (K A)⁻¹ / 2
  obtain ⟨t,A,_,cov,app,rep⟩ := exists_closed_cover_approximatesLinearOn_of_hasFDerivWithinAt
    f s (fderiv ℝ f) (fun x hx => (hf x hx).hasFDerivAt.hasFDerivWithinAt) r
    (fun a => (half_pos (inv_pos.mpr (pos a))).ne')
  rcases s.eq_empty_or_nonempty with e | ne
  · exact ⟨fun _ _ => 0,fun _ => ⟨_,LipschitzWith.const _⟩,by simp [e]⟩
  have u (n : ℕ) : ∃ (p : W → E) (k : ℝ≥0), LipschitzWith k p ∧ LeftInvOn p f (s ∩ t n) := by
    obtain ⟨x,hx,hA⟩ := rep ne n
    have low := anti (A n) (hA ▸ hi x hx)
    have b : AntilipschitzWith (K (A n)) ((s ∩ t n).domRestrict (A n)) :=
      fun x y => low x.val y.val
    exact inverse_on (b.add_sub_lipschitzWith (g := (s ∩ t n).domRestrict f)
      (app n).lipschitzWith_sub (half_lt_self (inv_pos.mpr (pos _))))
  choose P K hP c using u
  refine ⟨P,fun n => ⟨_,hP n⟩,fun x hx => ?_⟩
  obtain ⟨n,hn⟩ := mem_iUnion.mp (cov hx)
  exact ⟨n,c n ⟨hx,hn⟩⟩

end QINilpotent.PaperII.Leaf
