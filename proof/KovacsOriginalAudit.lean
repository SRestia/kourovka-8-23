import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-! Independent interpretations of the wording of Kovács' question. -/

namespace KovacsOriginalAudit

universe u v

def QuotientOfSubgroup (G : Type u) [Group G] (D : Type v) [Group D] : Prop :=
  ∃ S : Subgroup G, ∃ N : Subgroup S, ∃ hn : N.Normal,
    letI := hn
    Nonempty ((S ⧸ N) ≃* D)

theorem quotient_iff_epimorphism (G : Type u) [Group G] (D : Type v) [Group D] :
    QuotientOfSubgroup G D ↔ ∃ S : Subgroup G, ∃ f : S →* D, Function.Surjective f := by
  constructor
  · rintro ⟨S, N, hn, ⟨e⟩⟩
    let _ := hn
    exact ⟨S, e.toMonoidHom.comp (QuotientGroup.mk' N),
      e.surjective.comp (QuotientGroup.mk'_surjective N)⟩
  · rintro ⟨S, f, hf⟩
    exact ⟨S, f.ker, inferInstance, ⟨QuotientGroup.quotientKerEquivOfSurjective f hf⟩⟩

def LiteralQuestion : Prop :=
  ∀ (A B : Type) [Group A] [Group B],
    QuotientOfSubgroup (A × B) (DihedralGroup 9) →
    QuotientOfSubgroup A (DihedralGroup 9) ∨ QuotientOfSubgroup B (DihedralGroup 9)

example : Nat.card (DihedralGroup 9) = 18 := DihedralGroup.nat_card

end KovacsOriginalAudit
