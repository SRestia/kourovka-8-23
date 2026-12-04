import KovacsFinal
import KovacsSolvable
import Mathlib.Algebra.Group.ULift
import Mathlib.Algebra.Group.Prod
import Mathlib.GroupTheory.QuotientGroup.Basic
namespace Independent823
universe u v w
def SectionIso (D : Type u) (G : Type v) [Group D] [Group G] : Prop :=
  ∃ H : Subgroup G, ∃ N : Subgroup H, ∃ normal : N.Normal,
    letI := normal
    Nonempty ((H ⧸ N) ≃* D)
theorem iso_iff_epi (D : Type u) (G : Type v) [Group D] [Group G] :
    SectionIso D G ↔ Kovacs823.IsSection D G := by
  constructor
  · rintro ⟨H,N,normal,⟨i⟩⟩
    let _ := normal
    exact ⟨H, i.toMonoidHom.comp (QuotientGroup.mk' N), i.surjective.comp (QuotientGroup.mk'_surjective N)⟩
  · rintro ⟨H,f,hf⟩
    exact ⟨H, f.ker, inferInstance, ⟨QuotientGroup.quotientKerEquivOfSurjective f hf⟩⟩
theorem forward {D : Type u} {A : Type v} {B : Type w} [Group D] [Group A] [Group B]
    (e : A ≃* B) : Kovacs823.IsSection D A → Kovacs823.IsSection D B := by
  rintro ⟨H,f,hf⟩
  exact Kovacs823.section_of_injection_and_quotient (e.toMonoidHom.comp H.subtype)
    (e.injective.comp Subtype.val_injective) f hf
noncomputable abbrev A₀ := KovacsGroups.A KovacsInstance.model
noncomputable abbrev B₀ := KovacsGroups.B KovacsInstance.model
theorem originalAllUniverses :
    ¬ (∀ (A : Type u) (B : Type v) [Group A] [Group B],
      SectionIso (DihedralGroup 9) (A × B) →
      SectionIso (DihedralGroup 9) A ∨ SectionIso (DihedralGroup 9) B) := by
  intro answer
  let l : ULift.{u} A₀ ≃* A₀ := MulEquiv.ulift
  let r : ULift.{v} B₀ ≃* B₀ := MulEquiv.ulift
  have p := forward (l.symm.prodCongr r.symm) Kovacs823.explicit_factors.1
  rcases answer _ _ ((iso_iff_epi _ _).mpr p) with ha | hb
  · exact Kovacs823.explicit_factors.2.1 (forward l ((iso_iff_epi _ _).mp ha))
  · exact Kovacs823.explicit_factors.2.2 (forward r ((iso_iff_epi _ _).mp hb))
theorem originalSmall :
    ¬ (∀ (A B : Type) [Group A] [Group B],
      (∃ H : Subgroup (A × B), ∃ f : H →* DihedralGroup 9, Function.Surjective f) →
      (∃ H : Subgroup A, ∃ f : H →* DihedralGroup 9, Function.Surjective f) ∨
      (∃ H : Subgroup B, ∃ f : H →* DihedralGroup 9, Function.Surjective f)) :=
  Kovacs823.counterexample
theorem infiniteA : Infinite A₀ := by
  let j (n : ℤ) : A₀ := ⟨⟨0,0,n⟩, map_zero _⟩
  apply Infinite.of_injective j
  intro n m h
  exact congrArg (fun a : A₀ => a.val.n) h
theorem infiniteB : Infinite B₀ := by
  let j (n : ℤ) : B₀ := ⟨⟨0,0,n⟩, by change KovacsGroups.red 0 = KovacsInstance.model.chi 0; simp⟩
  apply Infinite.of_injective j
  intro n m h
  exact congrArg (fun a : B₀ => a.val.n) h
theorem A_onto_Z : Function.Surjective ((KovacsGroups.height KovacsInstance.model).comp
    (KovacsGroups.A KovacsInstance.model).subtype) := by
  intro n
  exact ⟨⟨⟨0,0,Multiplicative.toAdd n⟩,map_zero _⟩, rfl⟩
theorem B_onto_Z : Function.Surjective ((KovacsGroups.height KovacsInstance.model).comp
    (KovacsGroups.B KovacsInstance.model).subtype) := by
  intro n
  exact ⟨⟨⟨0,0,Multiplicative.toAdd n⟩,by change KovacsGroups.red 0 = KovacsInstance.model.chi 0; simp⟩, rfl⟩
#print axioms A_onto_Z
#print axioms B_onto_Z
theorem extraSolvable : Group.IsSolvable A₀ ∧ Group.IsSolvable B₀ :=
  KovacsGroups.Solvability.solvable_factors KovacsInstance.model
#print axioms extraSolvable
theorem orderCheck : Nat.card (DihedralGroup 9) = 18 := DihedralGroup.nat_card
set_option pp.universes true in
#check originalAllUniverses
#print axioms originalAllUniverses
#print axioms originalSmall
#print axioms infiniteA
#print axioms infiniteB
#print axioms orderCheck
#print axioms Kovacs823.counterexample
#print axioms Kovacs823.explicit_factors
#print axioms KovacsForm.exists_shift
#print axioms KovacsInstance.detect
end Independent823
