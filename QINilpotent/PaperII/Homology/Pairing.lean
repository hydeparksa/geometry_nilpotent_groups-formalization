module

public import QINilpotent.PaperII.Homology.Quotient

/-! The pairing separates the quotient. Every functional is induced
by a closed form of the same weight, and each cycle has a representative. -/
@[expose] public section
namespace QINilpotent.PaperII.Homology
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots Orbit Representation Forms Cartan
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {n j : ℕ}
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {σ : Action V W} {q : W →ₗ[ℝ] L}

noncomputable def evaluate (H : Stratified e D i c) (q : W →ₗ[ℝ] L) (n j : ℕ) :
    classes H q n j →ₗ[ℝ] Dual ℝ (cocycles H (n+1) j) :=
  (pairing H n j).comp ((chain q (n+1)).comp (classes H q n j).subtype)

omit [FiniteDimensional ℝ V] in
theorem evaluate_injective (H : Stratified e D i c) (q : W →ₗ[ℝ] L) (n j : ℕ) :
    Function.Injective (evaluate H q n j) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro v hv
  have b : v.val ∈ lifted q (boundaries H n j) :=
    ⟨v.property.1,LinearMap.mem_ker.mpr hv⟩
  apply Subtype.ext
  exact inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp v.property.2 _ b)

omit [FiniteDimensional ℝ V] in
theorem dual_form (ℓ : Dual ℝ (classes H q n j)) :
    ∃ α ∈ cocycles H (n+1) j, ∀ v : classes H q n j, ℓ v = chain q (n+1) v.val α := by
  let _ : Module.Free ℝ (cocycles H (n+1) j) := Module.Free.of_divisionRing ℝ (cocycles H (n+1) j)
  obtain ⟨f,rfl⟩ := LinearMap.dualMap_surjective_of_injective (evaluate_injective H q n j) ℓ
  obtain ⟨α,rfl⟩ := (Module.evalEquiv ℝ (cocycles H (n+1) j)).surjective f
  exact ⟨α.val,α.property,fun _ => rfl⟩

omit [FiniteDimensional ℝ V] in
theorem representative (H : Stratified e D i c) (hq : Function.Surjective q)
    {C : Chain L (n+1)} (hc : C ∈ cycles e D n j) :
    ∃ v : classes H q n j, C - chain q (n+1) v.val ∈ boundaries H n j := by
  obtain ⟨x,rfl⟩ := chain_surjective hq _ C
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.exists_add_mem_mem_orthogonal
    (K := lifted q (boundaries H n j)) x
  have t : chain q (n+1) y ∈ boundaries H n j := hy
  rw [map_add] at hc
  have hz' : chain q (n+1) z ∈ cycles e D n j := by
    exact ((cycles e D n j).add_mem_iff_right (x := chain q (n+1) y)
      (y := chain q (n+1) z) t.1).mp hc
  refine ⟨⟨z,hz',hz⟩,?_⟩
  change chain q (n+1) (y + z) - chain q (n+1) z ∈ _
  rw [map_add]
  have eq : chain q (n+1) y + chain q (n+1) z - chain q (n+1) z =
      chain q (n+1) y := add_sub_cancel_right (chain q (n+1) y) (chain q (n+1) z)
  exact eq.symm ▸ t

omit [FiniteDimensional ℝ V] in
theorem evaluate_range (H : Stratified e D i c) (hq : Function.Surjective q)
    (n j : ℕ) :
    LinearMap.range (evaluate H q n j) = (cycles e D n j).map (pairing H n j) := by
  ext f
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨chain q (n+1) v.val,v.property.1,rfl⟩
  · rintro ⟨C,hc,rfl⟩
    obtain ⟨v,hv⟩ := representative H hq hc
    exact ⟨v,((sub_eq_zero.mp ((map_sub _ _ _).symm.trans (LinearMap.mem_ker.mp hv.2)))).symm⟩

end QINilpotent.PaperII.Homology
