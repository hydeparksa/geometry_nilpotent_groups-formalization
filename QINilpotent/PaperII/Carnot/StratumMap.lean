module

public import QINilpotent.PaperII.Carnot.LeafSpaces

/-! Mapping iterated brackets under inclusions and quotients. The
ambient map need only be surjective on the chosen generators. -/
@[expose] public section
namespace QINilpotent.PaperII

variable {G B L M V W : Type*}
    [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [Group B] [MetricSpace B] [IsTopologicalGroup B]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {e : ExpChart G L} {d : ExpChart B M} {i : V →ₗ[ℝ] L} {j : W →ₗ[ℝ] M}

theorem map_stratum (A : L →ₗ[ℝ] M) (f : V →ₗ[ℝ] W)
    (surj : Function.Surjective f) (comm : ∀ v, A (i v) = j (f v))
    (br : ∀ x y, A (e.ad x y) = d.ad (A x) (A y)) (n : ℕ) :
    (stratum e i n).map A = stratum d j n := by
  induction n with
  | zero =>
    rw [stratum,stratum,← LinearMap.range_comp,
      show A.comp i = j.comp f from LinearMap.ext comm,LinearMap.range_comp,
      LinearMap.range_eq_top.mpr surj,Submodule.map_top]
  | succ n ih =>
    rw [stratum,stratum,Submodule.map_span,← ih]
    apply congrArg (Submodule.span ℝ)
    ext z
    constructor
    · rintro ⟨_,⟨v,y,hy,rfl⟩,rfl⟩
      exact ⟨f v,A y,⟨y,hy,rfl⟩,by rw [br,comm]⟩
    · rintro ⟨w,_,⟨y,hy,rfl⟩,rfl⟩
      obtain ⟨v,rfl⟩ := surj w
      exact ⟨_,⟨v,y,hy,rfl⟩,by rw [br,comm]⟩

theorem stratum_restrict (e : ExpChart G L) (i : V →ₗ[ℝ] L) (F : Submodule ℝ V) (n : ℕ) :
    stratum e (i.comp F.subtype) n ≤ stratum e i n := by
  induction n with
  | zero =>
    rw [stratum,stratum]
    rintro _ ⟨v,rfl⟩
    exact ⟨v.val,rfl⟩
  | succ n ih =>
    rw [stratum]
    apply Submodule.span_le.mpr
    rintro _ ⟨v,y,hy,rfl⟩
    exact mem_next_stratum v.val (ih hy)

end QINilpotent.PaperII
