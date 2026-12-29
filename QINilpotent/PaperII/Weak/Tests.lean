module

public import QINilpotent.PaperII.Weak.Bracket

/-! Paper II §2, red:module. Left invariant derivatives act on the real
test functions supported in any given set. The support never increases. -/
@[expose] public section
namespace QINilpotent.PaperII.Weak
open Module Filter Topology
open scoped ContDiff

variable {G L : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {Ω : Set G}

def tests (e : ExpChart G L) (Ω : Set G) : Submodule ℝ (G → ℝ) where
  carrier := {f | smooth e f ∧ HasCompactSupport f ∧ tsupport f ⊆ Ω}
  zero_mem' := ⟨contDiff_const,HasCompactSupport.zero,by simp⟩
  add_mem' := by
    rintro f g ⟨sf,cf,tf⟩ ⟨sg,cg,tg⟩
    exact ⟨ContDiff.add sf sg,cf.add cg,(tsupport_add f g).trans (Set.union_subset tf tg)⟩
  smul_mem' := by
    rintro c f ⟨sf,cf,tf⟩
    exact ⟨ContDiff.smul contDiff_const sf,cf.comp_left (g := fun r => c • r) (smul_zero _),
      (tsupport_smul_subset_right (fun _ => c) f).trans tf⟩

abbrev Test (e : ExpChart G L) (Ω : Set G) := ↥(tests e Ω)

theorem test_smooth (φ : Test e Ω) : smooth e φ.val := φ.property.1
theorem test_cont (φ : Test e Ω) : Continuous φ.val := (test_smooth φ).continuous
theorem test_compact (φ : Test e Ω) : HasCompactSupport φ.val := φ.property.2.1
theorem test_support (φ : Test e Ω) : tsupport φ.val ⊆ Ω := φ.property.2.2

variable [IsTopologicalGroup G] (law : smoothLaw e)

include law in
theorem field_support {f : G → ℝ} (hf : smooth e f) (v : L) :
    tsupport (field e v f) ⊆ tsupport f := by
  apply closure_minimal _ (isClosed_tsupport f)
  intro x hx
  by_contra hn
  have line : Tendsto (fun t : ℝ => x * e.exp (t • v)) (𝓝 0) (𝓝 x) := by
    simpa only [zero_smul,e.zero,mul_one] using
      (show Continuous (fun t : ℝ => x * e.exp (t • v)) from
        continuous_const.mul (e.exp.continuous.comp (continuous_id.smul continuous_const))).tendsto 0
  have eq : (fun t : ℝ => f (x * e.exp (t • v))) =ᶠ[𝓝 0] fun _ => 0 :=
    (notMem_tsupport_iff_eventuallyEq.mp hn).comp_tendsto line
  exact hx ((field_zero law hf x v).unique
    ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq eq))

noncomputable def testField (law : smoothLaw e) (Ω : Set G) : L →ₗ[ℝ] End ℝ (Test e Ω) where
  toFun v := {
    toFun φ := by
      have sub := field_support law (test_smooth φ) v
      exact ⟨field e v φ.val,(test_smooth φ).field law v,
        (test_compact φ).of_isClosed_subset (isClosed_tsupport _) sub,sub.trans (test_support φ)⟩
    map_add' := by
      intro φ ψ
      apply Subtype.ext
      funext x
      exact (field_zero law (test_smooth (φ+ψ)) x v).unique
        ((field_zero law (test_smooth φ) x v).add (field_zero law (test_smooth ψ) x v))
    map_smul' := by
      intro c φ
      apply Subtype.ext
      funext x
      exact (field_zero law (test_smooth (c • φ)) x v).unique
        ((field_zero law (test_smooth φ) x v).const_smul c) }
  map_add' := by
    intro v w
    apply LinearMap.ext
    intro φ
    apply Subtype.ext
    funext x
    exact map_add (gradient e φ.val x) v w
  map_smul' := by
    intro c v
    apply LinearMap.ext
    intro φ
    apply Subtype.ext
    funext x
    exact map_smul (gradient e φ.val x) c v

theorem testField_val (v : L) (φ : Test e Ω) :
    (testField law Ω v φ).val = field e v φ.val := rfl

theorem testField_bracket (T : Triangular e) (a b : L) (φ : Test e Ω) :
    testField law Ω a (testField law Ω b φ) - testField law Ω b (testField law Ω a φ) =
    testField law Ω (bracket T a b) φ :=
  Subtype.ext (funext fun x => field_commutator T law (test_smooth φ) x a b)

end QINilpotent.PaperII.Weak
