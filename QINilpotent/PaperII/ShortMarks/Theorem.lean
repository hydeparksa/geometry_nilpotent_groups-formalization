module

public import QINilpotent.PaperII.ShortWall.Theorem
public import QINilpotent.PaperII.Wall.Gap

/-! Paper II, short:marks. An exposing direction proves properness. The second loss forces mark one, and reflection puts the lowering space inside a line. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Variation MatrixGroup Orbit Retract Adapted Roots
open QINilpotent.PaperII.Span Strings Diagram Parabolic
open Stratified Admissible Flow
open scoped InnerProduct
open FaceOrbit
variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F W : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
open MeasureTheory Measure
variable [MeasurableSpace G] [BorelSpace G] {vol : Measure G} [IsHaarMeasure vol]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G] {B : G ≃ G}
    {J : Set (T →ₗ[ℝ] ℝ)}

theorem proper_wall (p : Generated M Y μ) (rank : ∃ β ∈ nodes M Y, β ≠ α)
    (a : α ∈ nodes M Y) : piece μ {α} ≠ ⊤ := by
  obtain ⟨β,b,n⟩ := rank
  obtain ⟨Z,o⟩ := outside p.toChamber (singleton_subset_iff.mpr a)
  intro w
  have t : piece μ {α} ≤ (Z.val.toLinearMap - μ Z • LinearMap.id).ker := by
    refine face_le fun ν u y k => ?_
    have f := ((p.exposes o).on_face ν u.1).mp u
    change Z.val y - μ Z • y = 0
    rw [mem_hSpace.mp k,f,sub_self]
  rw [w] at t
  have s (v : V) : Z.val v = μ Z • v := sub_eq_zero.mp (t (Submodule.mem_top : v ∈ (⊤ : Submodule ℝ V)))
  obtain ⟨X,h,k⟩ := mem_adjointWeights.mp b.1.2
  have r := h.2 Z
  rw [LinearMap.neg_apply,o.unit β b n,neg_one_smul] at r
  apply k
  apply ContinuousLinearMap.ext
  intro v
  have z : Z.val (X v) - X (Z.val v) = -X v := DFunLike.congr_fun r v
  rw [s,s,map_smul,sub_self] at z
  exact neg_eq_zero.mp z.symm

theorem mark_line (p : Generated M Y μ) (l : finrank ℝ (hSpace T μ) = 1)
    (a : α ∈ active M Y μ) (q : μ (coroot α) = 1) :
    finrank ℝ (rootSpace M T (-α)) = 1 := by
  obtain ⟨x,m,n⟩ := mem_weights.mp p.highest.occurs
  let L : rootSpace M T (-α) →ₗ[ℝ] hSpace T (μ - α) :=
    ((ContinuousLinearMap.apply ℝ V x).toLinearMap.domRestrict (rootSpace M T (-α))).codRestrict _
      (fun X => by rw [sub_eq_add_neg]; exact root_shift X.property m)
  have f : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    refine bot_unique fun X h => (Submodule.mem_bot ℝ).mpr (Subtype.ext ?_)
    exact of_not_not fun z => p.move p.highest a X.property z m n
      (congrArg Subtype.val (LinearMap.mem_ker.mp h))
  have b := (mirror_size p.toChamber a.1 μ).trans l
  rw [mirror,q,one_smul] at b
  refine le_antisymm ((LinearMap.finrank_le_finrank_of_injective f).trans b.le) ?_
  exact Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr a.1.2)

theorem Context.marks (r : Context H vol B) (p : Generated (fullGroup H.horizontal) Y μ)
    (l : finrank ℝ (hSpace T μ) = 1)
    (rank : ∃ β ∈ nodes (fullGroup H.horizontal) Y, β ≠ α)
    (a : α ∈ nodes (fullGroup H.horizontal) Y) (b : α ∈ active (fullGroup H.horizontal) Y μ) :
    μ (coroot α) = 1 ∧ finrank ℝ (rootSpace (fullGroup H.horizontal) T (-α)) = 1 ∧
    α + α ∉ positive (fullGroup H.horizontal) Y ∧ Path.Commutes e i (piece μ {α}) := by
  obtain ⟨t,z⟩ := r.face p l (singleton_subset_iff.mpr a) ⟨α,rfl,b⟩ (proper_wall p rank a)
  have q : μ (coroot α) = 1 := by
    refine le_antisymm ?_ ?_
    · by_contra! h
      obtain ⟨x,m,n⟩ := mem_weights.mp p.highest.occurs
      have u := Wall.Full.single α
      exact Wall.second p a.1 h m n ((z (Wall.wide p a h)).2 x m n _ (u.add u.mem))
    obtain ⟨d,e⟩ := p.mark a.1
    have h := (p.active_iff a.1).mp b
    rw [e] at h ⊢
    exact_mod_cast (show 1 ≤ d from Nat.one_le_of_lt (by exact_mod_cast h))
  have v := mark_line p l b q
  exact ⟨q,v,fun k => line_reduced p.toChamber a.1 v k.2,t⟩

end QINilpotent.PaperII.Short
