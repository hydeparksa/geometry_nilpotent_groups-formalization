module

public import QINilpotent.PaperII.Bigrading.Basis
public import QINilpotent.PaperII.Bigrading.Shape
public import QINilpotent.PaperII.Assignment.Coordinates
public import QINilpotent.PaperII.Retract.Extension

/-! Two horizontal generators and the automorphisms needed to separate
their degrees. No restriction on the other automorphisms is needed yet. -/
@[expose] public section
namespace QINilpotent.PaperII.Bigrading
open Module Set Parity
open scoped ContDiff

open Variation Adapted Homology Retract
variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {n j : ℕ}
    {x y : V} {s t : ℝ} {ι : Type} [Fintype ι] {b : Basis ι ℝ L}
    {w : ι → Parity.Degree} {P : Multiset Parity.Degree}

structure Plane (H : Stratified e D i c) (x y : V) : Prop where
  left : x ≠ 0
  span : ∀ v, ∃ r s : ℝ, v = r • x + s • y
  scales : ∀ s t : ℝ, 0 < s → 0 < t →
    ∃ a ∈ fullGroup H.horizontal, a x = s • x ∧ a y = t • y
  swap : ∃ a ∈ fullGroup H.horizontal, ∃ s t : ℝ, a x = s • y ∧ a y = t • x

theorem on_first (m : Realises H a A) (h : a x = s • y) : A (i x) = s • i y := by
  have k : A (i x) = i (a x) := (lifts m).first x
  rw [k,h,map_smul]

omit [FiniteDimensional ℝ V] in
theorem Plane.nonzero (h : Plane H x y) (f : H.tensor.first = ⊥) :
    e.ad (i x) (e.ad (i x) (i y)) ≠ 0 := by
  intro eq
  have d : H.tensor.T x x y = 0 := eq
  have k : H.tensor.T x y x = 0 := by rw [H.tensor.skew,d,neg_zero]
  have z (v : V) : H.tensor.T x v v = 0 := by
    rw [H.tensor_eval, ExpChart.ad_self H.smooth,map_zero]
  apply h.left
  rw [← Submodule.mem_bot (R := ℝ), ← f,H.tensor.mem_first]
  intro u v
  obtain ⟨r,s,rfl⟩ := h.span u
  obtain ⟨a,b,rfl⟩ := h.span v
  simp [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,z,d,k]

omit [FiniteDimensional ℝ V] in
theorem Plane.total (h : Plane H x y) : ⨆ p, part e (i x) (i y) p = ⊤ := by
  let S := ⨆ p, part e (i x) (i y) p
  have mem {a b : ℤ} {z : L} (d : Word e (i x) (i y) a b z) : z ∈ S :=
    Submodule.mem_iSup_of_mem (a,b) d.mem
  apply H.eq_top
  · intro v
    obtain ⟨r,s,rfl⟩ := h.span v
    rw [map_add,map_smul,map_smul]
    exact S.add_mem (S.smul_mem r (mem .left)) (S.smul_mem s (mem .right))
  intro v z hz
  obtain ⟨r,s,rfl⟩ := h.span v
  suffices S ≤ S.comap (e.ad (i (r • x + s • y))).toLinearMap from this hz
  refine iSup_le fun ⟨a,b⟩ => Submodule.span_le.mpr ?_
  intro u d
  change Word e (i x) (i y) a b u at d
  change e.ad (i (r • x + s • y)) u ∈ S
  simp only [map_add,map_smul,add_apply,smul_apply]
  exact S.add_mem (S.smul_mem r (mem d.first)) (S.smul_mem s (mem d.second))

theorem Plane.grading (h : Plane H x y) :
    ∃ (ι : Type) (_ : Fintype ι) (b : Basis ι ℝ L) (w : ι → Parity.Degree),
      Grading e (i x) (i y) b w := by
  obtain ⟨a,ma,k,l⟩ := h.scales 2 3 (by norm_num) (by norm_num)
  obtain ⟨A,m⟩ := realisation ma
  exact Bigrading.grading (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (independent (bracket m) (on_first m k) (on_first m l)) h.total)

theorem Plane.symmetric (h : Plane H x y) (u : Profile e (i x) (i y) P) (r s : ℤ) :
    P.count (r,s) = P.count (s,r) := by
  obtain ⟨a,ma,_,_,k,l⟩ := h.swap
  obtain ⟨A,m⟩ := realisation ma
  exact u.symmetric (bracket m) (Assignment.linear_injective m) (on_first m k) (on_first m l) r s

/-- Paper II §5, red:parity, for the actual dimensions of the word spaces. -/
theorem red_parity (h : Plane H x y) (f : H.tensor.first = ⊥)
    (u : Profile e (i x) (i y) P) : P.sum.1 = P.sum.2 ∧ Witnesses P :=
  ⟨sum_symmetric (h.symmetric u),u.witnesses H.smooth (h.symmetric u) (h.nonzero f)⟩

end QINilpotent.PaperII.Bigrading
