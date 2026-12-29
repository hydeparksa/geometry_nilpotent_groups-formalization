module

public import QINilpotent.PaperII.Bigrading.Power
public import QINilpotent.PaperII.Bigrading.Profile

/-! Diagonal and antidiagonal maps on words. A single separating
operator suffices for independence of the degree spaces. -/
@[expose] public section
namespace QINilpotent.PaperII.Bigrading
open Module Set Parity
open scoped ContDiff

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} (law : ContDiff ℝ ∞ e.product) {x y : L} {z : L}
    {a b : ℤ} {p q : Parity.Degree} {m n : ℕ}
    {A : L →L[ℝ] L} {s t : ℝ}
    (br : ∀ v w, A (e.ad v w) = e.ad (A v) (A w))

include br

theorem Word.eigen (h : Word e x y a b z) (hs : s ≠ 0) (ht : t ≠ 0)
    (hx : A x = s • x) (hy : A y = t • y) : A z = power s t (a,b) • z := by
  induction h with
  | left => simpa [power] using hx
  | right => simpa [power] using hy
  | first _ ih =>
    rw [br,hx,ih]
    simp only [map_smul,smul_apply,smul_smul]
    simp only [power,zpow_add₀ hs,zpow_one]
    ring_nf
  | second _ ih =>
    rw [br,hy,ih]
    simp only [map_smul,smul_apply,smul_smul]
    simp only [power,zpow_add₀ ht,zpow_one]
    ring_nf

theorem part_le (hs : s ≠ 0) (ht : t ≠ 0) (hx : A x = s • x) (hy : A y = t • y)
    (p : Parity.Degree) : part e x y p ≤ End.eigenspace A.toLinearMap (power s t p) := by
  apply Submodule.span_le.mpr
  intro z h
  exact End.mem_eigenspace_iff.mpr (Word.eigen br h hs ht hx hy)

theorem independent (hx : A x = (2:ℝ) • x) (hy : A y = (3:ℝ) • y) :
    iSupIndep (part e x y) :=
  ((End.eigenspaces_iSupIndep A.toLinearMap).comp code_injective).mono
    (fun p => part_le br (by norm_num) (by norm_num) hx hy p)

theorem Word.exchange (h : Word e x y a b z) (hx : A x = s • y) (hy : A y = t • x) :
    ∃ w, Word e x y b a w ∧ ∃ c : ℝ, A z = c • w := by
  induction h with
  | left => exact ⟨_,.right,s,hx⟩
  | right => exact ⟨_,.left,t,hy⟩
  | first _ ih =>
    obtain ⟨w,d,c,k⟩ := ih
    refine ⟨_,.second d,c*s,?_⟩
    rw [br,hx,k]
    simp only [map_smul,smul_apply,smul_smul]
  | second _ ih =>
    obtain ⟨w,d,c,k⟩ := ih
    refine ⟨_,.first d,c*t,?_⟩
    rw [br,hy,k]
    simp only [map_smul,smul_apply,smul_smul]

theorem exchange (hx : A x = s • y) (hy : A y = t • x) (hz : z ∈ part e x y (a,b)) :
    A z ∈ part e x y (b,a) := by
  suffices part e x y (a,b) ≤ (part e x y (b,a)).comap A.toLinearMap from this hz
  apply Submodule.span_le.mpr
  intro u d
  obtain ⟨w,m,c,h⟩ := Word.exchange br d hx hy
  exact Submodule.mem_comap.mpr (show A u ∈ _ by rw [h]; exact Submodule.smul_mem _ c m.mem)

theorem Profile.symmetric [FiniteDimensional ℝ L] {P : Multiset Parity.Degree}
    (h : Profile e x y P) (inj : Function.Injective A)
    (hx : A x = s • y) (hy : A y = t • x) (a b : ℤ) :
    P.count (a,b) = P.count (b,a) := by
  have le (a b : ℤ) : finrank ℝ (part e x y (a,b)) ≤ finrank ℝ (part e x y (b,a)) := by
    let f := (A.toLinearMap.comp (part e x y (a,b)).subtype).codRestrict (part e x y (b,a))
      (fun z => exchange br hx hy z.property)
    exact LinearMap.finrank_le_finrank_of_injective (f := f)
      fun _ _ e => Subtype.ext (inj (congrArg Subtype.val e))
  rw [h.count,h.count]
  exact le_antisymm (le a b) (le b a)

end QINilpotent.PaperII.Bigrading
