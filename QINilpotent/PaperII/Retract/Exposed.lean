module

public import QINilpotent.PaperII.Retract.Class

/-! Horizontal spaces on an exposed face. The set of weights can
have arbitrary multiplicities and the exposing direction may be singular. -/
@[expose] public section
namespace QINilpotent.PaperII.Retract
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots Orbit Representation Forms Homology Euler Stratified
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {E F : Submodule ℝ V} {S R : Set (T →ₗ[ℝ] ℝ)} {r s : ℝ}

noncomputable def faceSpace (S : Set (T →ₗ[ℝ] ℝ)) : Submodule ℝ V :=
  ⨆ μ : S, hSpace T μ.val

structure Exposes (D : T) (r : ℝ) (S : Set (T →ₗ[ℝ] ℝ)) : Prop where
  subset : S ⊆ hWeights T
  bound : ∀ μ ∈ hWeights T, μ D ≤ r
  on_face : ∀ μ ∈ hWeights T, μ ∈ S ↔ μ D = r

omit [FiniteDimensional ℝ V] in
theorem in_face (m : μ ∈ S) : hSpace T μ ≤ faceSpace S :=
  le_iSup (fun ν : S => hSpace T ν.val) ⟨μ,m⟩

omit [FiniteDimensional ℝ V] in
theorem face_le (h : ∀ μ ∈ S, hSpace T μ ≤ E) : faceSpace S ≤ E :=
  iSup_le fun μ => h μ.val μ.property

omit [FiniteDimensional ℝ V] in
theorem face_mono (h : S ⊆ R) : faceSpace S ≤ faceSpace R :=
  face_le fun _ m => in_face (h m)

omit [FiniteDimensional ℝ V] in
theorem face_singleton (μ : T →ₗ[ℝ] ℝ) : faceSpace {μ} = hSpace T μ :=
  le_antisymm (face_le (fun _ m => (mem_singleton_iff.mp m) ▸ le_rfl)) (in_face rfl)

omit [FiniteDimensional ℝ V] in
theorem face_induction {motive : V → Prop} (hx : x ∈ faceSpace S)
    (mem : ∀ μ ∈ S, ∀ y ∈ hSpace T μ, motive y)
    (zero : motive 0) (add : ∀ y z, motive y → motive z → motive (y+z)) : motive x :=
  Submodule.iSup_induction _ (motive:=motive) hx (fun μ => mem _ μ.property) zero add

theorem off_face (t : Commuting G T) (h : μ ∉ S) : hSpace T μ ≤ (faceSpace S)ᗮ := by
  intro x hx y hy
  refine face_induction (motive:=fun z => ⟪z,x⟫ = 0) hy ?_ (inner_zero_left _) ?_
  · intro ν m z hz
    exact t.orthogonal (show ν ≠ μ from fun e => h (e ▸ m)) hz hx
  · intro z w a b
    rw [inner_add_left,a,b,add_zero]

omit [FiniteDimensional ℝ V] in
theorem Exposes.eigen (f : Exposes D r S) (hx : x ∈ faceSpace S) : D.val x = r • x := by
  refine face_induction (motive:=fun z => D.val z = r • z) hx ?_ ?_ ?_
  · intro μ m y hy
    rw [mem_hSpace.mp hy D,(f.on_face μ (f.subset m)).mp m]
  · rw [map_zero,smul_zero]
  · intro y z a b
    rw [map_add,a,b,smul_add]

omit [FiniteDimensional ℝ V] in
theorem expose_singleton (h : TopWeight D μ) (k : Separates D (hWeights T)) :
    Exposes D (μ D) {μ} :=
  ⟨singleton_subset_iff.mpr h.occurs,h.top,fun _ m =>
    ⟨fun a => congrArg (fun z : T →ₗ[ℝ] ℝ => z D) a,fun a => k m h.occurs a⟩⟩

end QINilpotent.PaperII.Retract
