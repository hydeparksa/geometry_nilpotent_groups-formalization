module

public import QINilpotent.Common.Triple

/-! Algebraic part of the removal of the common kernel in Paper I §8 and on
   the stable leaves of Paper II §2.
The quotient need not have zero first kernel. -/
@[expose] public section
namespace QINilpotent.Triple
variable {V Z : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup Z] [Module ℝ Z] (t : Triple V Z)

theorem congr_mod_common {a b c x y z : V}
    (ha : a - x ∈ t.common) (hb : b - y ∈ t.common) (hc : c - z ∈ t.common) :
    t.T a b c = t.T x y z := by
  have e := t.mem_first.mp (t.common_le_first ha) b c
  have f := t.middle_zero hb x c
  have g := t.mem_common.mp hc x y
  simp only [map_sub, LinearMap.sub_apply, sub_eq_zero] at e f g
  exact e.trans (f.trans g)

def pull {W : Type*} [AddCommGroup W] [Module ℝ W] (s : W →ₗ[ℝ] V) : Triple W Z where
  T := {
    toFun := fun x => ((t.T (s x)).compl₂ s).comp s
    map_add' := by
      intro x y
      apply LinearMap.ext
      intro z
      apply LinearMap.ext
      intro w
      simp
    map_smul' := by
      intro r x
      apply LinearMap.ext
      intro z
      apply LinearMap.ext
      intro w
      simp }
  skew := fun x y z => t.skew (s x) (s y) (s z)
  cyclic := fun x y z => t.cyclic (s x) (s y) (s z)

theorem remove_common :
    ∃ q : Triple (V ⧸ t.common) Z,
      (∀ x y z, q.T (t.common.mkQ x) (t.common.mkQ y) (t.common.mkQ z) = t.T x y z) ∧
      q.common = ⊥ ∧ (∀ x, t.common.mkQ x ∈ q.first ↔ x ∈ t.first) := by
  obtain ⟨s, hs⟩ := t.common.mkQ.exists_rightInverse_of_surjective t.common.range_mkQ
  have diff (x : V) : s (t.common.mkQ x) - x ∈ t.common := by
    have e : t.common.mkQ (s (t.common.mkQ x)) = t.common.mkQ x :=
      LinearMap.congr_fun hs (t.common.mkQ x)
    have ker : s (t.common.mkQ x) - x ∈ t.common.mkQ.ker := by
      rw [LinearMap.mem_ker, map_sub, e, sub_self]
    rw [t.common.ker_mkQ] at ker
    exact ker
  let q := t.pull s
  have eval (x y z : V) :
      q.T (t.common.mkQ x) (t.common.mkQ y) (t.common.mkQ z) = t.T x y z :=
    t.congr_mod_common (diff x) (diff y) (diff z)
  refine ⟨q, eval, bot_unique ?_, ?_⟩
  · intro w hw
    obtain ⟨z, rfl⟩ := t.common.mkQ_surjective w
    change t.common.mkQ z = 0
    rw [← LinearMap.mem_ker, t.common.ker_mkQ]
    apply t.mem_common.mpr
    intro x y
    rw [← eval]
    exact q.mem_common.mp hw _ _
  · intro x
    rw [q.mem_first, t.mem_first]
    constructor
    · intro h y z
      rw [← eval, h]
    · intro h y z
      obtain ⟨b, rfl⟩ := t.common.mkQ_surjective y
      obtain ⟨c, rfl⟩ := t.common.mkQ_surjective z
      rw [eval, h]

end QINilpotent.Triple
