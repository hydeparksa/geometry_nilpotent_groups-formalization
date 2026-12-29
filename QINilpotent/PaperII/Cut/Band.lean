module

public import QINilpotent.PaperII.FlagVolume.Recognition

/-! Split the real positive spectrum of an automorphism at one.
Logarithmic eigenvalues add under the Lie bracket. -/
@[expose] public section
namespace QINilpotent.PaperII.Cut
open Module Filter Topology Set Metric Variation Adapted Homology Retract
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {A : L →L[ℝ] L} {x y : L} {r s : ℝ} {S R : Set ℝ} {P Q : Submodule ℝ L}

noncomputable def eig (A : L →L[ℝ] L) (r : ℝ) :=
  End.eigenspace A.toLinearMap (Real.exp r)

noncomputable def band (A : L →L[ℝ] L) (S : Set ℝ) :=
  ⨆ r : S, eig A r

theorem mem_eig : x ∈ eig A r ↔ A x = Real.exp r • x := End.mem_eigenspace_iff

theorem fixed : x ∈ eig A 0 ↔ A x = x := by rw [mem_eig,Real.exp_zero,one_smul]

theorem in_band (h : r ∈ S) : eig A r ≤ band A S := le_iSup (fun t : S => eig A t) ⟨r,h⟩

theorem band_induction {motive : L → Prop} (hx : x ∈ band A S)
    (mem : ∀ r ∈ S, ∀ y ∈ eig A r, motive y)
    (zero : motive 0) (add : ∀ y z, motive y → motive z → motive (y+z)) : motive x :=
  Submodule.iSup_induction _ (motive:=motive) hx (fun μ => mem _ μ.property) zero add

theorem band_le (h : ∀ r ∈ S, eig A r ≤ P) : band A S ≤ P := iSup_le fun t => h _ t.property

theorem band_disjoint (A : L →L[ℝ] L) (h : Disjoint S R) : Disjoint (band A S) (band A R) := by
  have t : iSupIndep (eig A) := (End.eigenspaces_iSupIndep A.toLinearMap).comp Real.exp_injective
  unfold band
  rw [iSup_subtype,iSup_subtype]
  exact t.disjoint_biSup_biSup h

theorem separate (p : P ≤ eig A 0) (q : Q ≤ eig A 0) (h : Disjoint P Q) :
    Disjoint (band A (Ioi 0) ⊔ P) (band A (Iio 0) ⊔ Q) := by
  apply Submodule.disjoint_def.mpr
  intro z l r
  have nz : z ∈ band A (Ici 0) :=
    (show band A (Ioi 0) ⊔ P ≤ band A (Ici 0) from
      sup_le (band_le fun _ hr => in_band (le_of_lt hr)) (p.trans (in_band le_rfl))) l
  obtain ⟨x,hx,y,hy,eq⟩ := Submodule.mem_sup.mp r
  have xp : x ∈ band A (Ici 0) := by
    have d := (band A (Ici 0)).sub_mem nz (in_band le_rfl (q hy))
    rwa [← eq,add_sub_cancel_right] at d
  have xz := Submodule.disjoint_def.mp (band_disjoint A (Set.Iio_disjoint_Ici le_rfl)) x hx xp
  rw [xz,zero_add] at eq
  subst y
  obtain ⟨x,hx,y,hy',eq⟩ := Submodule.mem_sup.mp l
  have xf : x ∈ eig A 0 := by
    have d := (eig A 0).sub_mem (q hy) (p hy')
    rwa [← eq,add_sub_cancel_right] at d
  have xz := Submodule.disjoint_def.mp (band_disjoint A (Set.Ioi_disjoint_Iic le_rfl)) x hx
    (in_band le_rfl xf)
  rw [xz,zero_add] at eq
  exact Submodule.disjoint_def.mp h z (eq ▸ hy') hy

end QINilpotent.PaperII.Cut
