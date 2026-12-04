import KovacsFactorProperties
import KovacsFinal
namespace IndependentGenerators823
open KovacsGroups KovacsGeneration
open KovacsInstance (model)
private theorem generatedInside {G : Type*} [Group G] (K : Subgroup G) (x y : K)
    (h : Subgroup.closure ({(x : G), (y : G)} : Set G) = K) :
    Subgroup.closure ({x,y} : Set K) = ⊤ := by
  have hmap : (Subgroup.closure ({x,y} : Set K)).map K.subtype = K := by
    rw [MonoidHom.map_closure, Set.image_pair]
    exact h
  apply eq_top_iff.mpr
  intro z _
  have hz : z.val ∈ (Subgroup.closure ({x,y} : Set K)).map K.subtype := hmap.symm ▸ z.property
  obtain ⟨w, hw, he⟩ := hz
  exact (Subtype.ext he : w=z) ▸ hw
theorem checkExactPair :
    Subgroup.closure ({(⟨Finsupp.single 0 1,0,0⟩ : Elem model), ⟨0,0,1⟩} : Set (Elem model)) = A model ∧
    Subgroup.closure ({(⟨Finsupp.single 0 1,1,0⟩ : Elem model), ⟨0,0,1⟩} : Set (Elem model)) = B model :=
  Kovacs823.explicit_generators
theorem sameWitness :
    (∃ x y : A model, Subgroup.closure ({x,y} : Set (A model)) = ⊤) ∧
    (∃ x y : B model, Subgroup.closure ({x,y} : Set (B model)) = ⊤) ∧
    Kovacs823.IsSection (DihedralGroup 9) (A model × B model) ∧
    ¬ Kovacs823.IsSection (DihedralGroup 9) (A model) ∧
    ¬ Kovacs823.IsSection (DihedralGroup 9) (B model) := by
  have ha : generated 0 = A model := Kovacs823.explicit_generators.1
  have hb : generated 1 = B model := Kovacs823.explicit_generators.2
  let a : A model := ⟨lamp 0, ha ▸ lamp_mem 0⟩
  let t : A model := ⟨time 1, ha ▸ time_one_mem 0⟩
  let b : B model := ⟨lamp 1, hb ▸ lamp_mem 1⟩
  let s : B model := ⟨time 1, hb ▸ time_one_mem 1⟩
  exact ⟨⟨a,t,generatedInside (A model) a t ha⟩,
    ⟨b,s,generatedInside (B model) b s hb⟩,Kovacs823.explicit_factors⟩
#print axioms KovacsLamps.all_vectors
#print axioms Kovacs823.explicit_generators
#print axioms Kovacs823.explicit_infinite_solvable
#print axioms checkExactPair
#print axioms sameWitness
end IndependentGenerators823
