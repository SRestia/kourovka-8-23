import KovacsExclude
import KovacsInstance

namespace Kovacs823

/-- The two explicit infinite factors witness failure of the unrestricted assertion. -/
theorem explicit_factors :
    IsSection D18 (KovacsGroups.A KovacsInstance.model × KovacsGroups.B KovacsInstance.model) ∧
    ¬ IsSection D18 (KovacsGroups.A KovacsInstance.model) ∧
    ¬ IsSection D18 (KovacsGroups.B KovacsInstance.model) :=
  ⟨KovacsGroups.product_section _ KovacsInstance.chi_surjective,
   KovacsExclude.exclude_A _,
   KovacsExclude.exclude_B _ KovacsInstance.detect⟩

/-- Negative answer to L. G. Kovács' question 8.23, with dihedral group of order 18. -/
theorem counterexample : ¬ OriginalQuestion.{0,0} :=
  negate_of_concrete_factors explicit_factors.1 explicit_factors.2.1 explicit_factors.2.2

end Kovacs823
