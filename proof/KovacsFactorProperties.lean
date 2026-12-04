import KovacsLamps
import KovacsSolvable
import KovacsExclude

namespace Kovacs823

open KovacsGroups KovacsGeneration
open KovacsInstance (model)

/-- These are the exact factors used in the formal counterexample, with their concrete
two-element generating sets in the common ambient group. -/
theorem explicit_generators :
    Subgroup.closure {lamp 0, time 1} = A model ∧
    Subgroup.closure {lamp 1, time 1} = B model :=
  ⟨generate_A (KovacsLamps.all_vectors 0), generate_B (KovacsLamps.all_vectors 1)⟩

theorem explicit_infinite_solvable :
    (Infinite (A model) ∧ Group.IsSolvable (A model)) ∧
    (Infinite (B model) ∧ Group.IsSolvable (B model)) :=
  ⟨⟨KovacsExclude.infinite_A model, (Solvability.solvable_factors model).1⟩,
   ⟨KovacsExclude.infinite_B model, (Solvability.solvable_factors model).2⟩⟩

end Kovacs823
