import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic

namespace Kovacs823

universe u v w z

abbrev D18 := DihedralGroup 9

theorem target_card : Nat.card D18 = 18 := DihedralGroup.nat_card

/-- A section is a quotient of a subgroup. -/
def IsSection (D : Type v) (A : Type u) [Group D] [Group A] : Prop :=
  ∃ S : Subgroup A, ∃ f : S →* D, Function.Surjective f

/-- The unrestricted direct-product question at the indicated universe levels. -/
def OriginalQuestion : Prop :=
  ∀ (A : Type u) (B : Type v) [Group A] [Group B],
    IsSection D18 (A × B) → IsSection D18 A ∨ IsSection D18 B

/-- Evaluate a two-letter group word. -/
def eval {A : Type u} [Group A] (p : Bool → A) : FreeGroup Bool →* A := FreeGroup.lift p

theorem map_eval {A : Type u} {B : Type v} [Group A] [Group B] (f : A →* B)
    (p : Bool → A) (word : FreeGroup Bool) :
    f (eval p word) = eval (fun i => f (p i)) word := by
  exact FreeGroup.lift_unique (f.comp (eval p)) (by intro i; simp [eval])

def targetPair : Bool → D18
  | false => DihedralGroup.r 1
  | true => DihedralGroup.sr 0

/-- Every marked pair violates a relation required by a map to the target pair. -/
def PairObstructions {A : Type u} [Group A] (D : Type v) [Group D]
    (d : Bool → D) : Prop :=
  ∀ p : Bool → A, ∃ word : FreeGroup Bool, eval p word = 1 ∧ eval d word ≠ 1

theorem noSection_of_pairObstructions {A : Type u} {D : Type v} [Group A] [Group D]
    {d : Bool → D} (h : PairObstructions (A := A) D d) : ¬ IsSection D A := by
  rintro ⟨S, f, hf⟩
  choose p hp using fun i => hf (d i)
  obtain ⟨word, hword, hbad⟩ := h (fun i => S.subtype (p i))
  have hS : eval p word = 1 := by
    apply Subtype.ext
    exact (map_eval S.subtype p word).trans hword
  apply hbad
  calc
    eval d word = eval (fun i => f (p i)) word := by simp only [hp]
    _ = f (eval p word) := (map_eval f p word).symm
    _ = 1 := by rw [hS, map_one]

theorem section_of_injection_and_quotient {G : Type u} {A : Type v} {D : Type w}
    [Group G] [Group A] [Group D] (i : G →* A) (hi : Function.Injective i)
    (f : G →* D) (hf : Function.Surjective f) : IsSection D A := by
  let e := MonoidHom.ofInjective hi
  exact ⟨i.range, f.comp e.symm.toMonoidHom, hf.comp e.symm.surjective⟩

/-- The two coset maps represent the subdirect embedding when their kernels are disjoint. -/
theorem section_of_disjoint_axes {G : Type u} {D : Type v} [Group G] [Group D]
    (L R : Subgroup G) [L.Normal] [R.Normal] (hLR : Disjoint L R)
    (f : G →* D) (hf : Function.Surjective f) : IsSection D ((G ⧸ L) × (G ⧸ R)) := by
  let i := (QuotientGroup.mk' L).prod (QuotientGroup.mk' R)
  apply section_of_injection_and_quotient i _ f hf
  apply (MonoidHom.ker_eq_bot_iff _).mp
  simpa [i, MonoidHom.ker_prod, QuotientGroup.ker_mk'] using hLR.eq_bot

/-- A witness at any finite stage remains valid at a quotient limit. -/
theorem obstructions_in_quotient {F : Type u} {A : Type v} {D : Type w}
    [Group F] [Group A] [Group D] (q : F →* A) (hq : Function.Surjective q)
    (K : ℕ → Subgroup F) (hK : ∀ n, K n ≤ q.ker) (d : Bool → D)
    (h : ∀ p : Bool → F, ∃ n, ∃ word : FreeGroup Bool,
      eval p word ∈ K n ∧ eval d word ≠ 1) : PairObstructions (A := A) D d := by
  intro a
  choose p hp using fun i => hq (a i)
  obtain ⟨n, word, hw, hd⟩ := h p
  refine ⟨word, ?_, hd⟩
  have hqword : q (eval p word) = 1 := hK n hw
  simpa only [map_eval, hp] using hqword

/-- The algebraic endpoint of the construction. No existence of the geometric input is assumed
globally: all required witnesses are explicit hypotheses of this conditional theorem. -/
theorem negate_of_axes_and_obstructions {G : Type u} [Group G]
    (L R : Subgroup G) [L.Normal] [R.Normal] (hLR : Disjoint L R)
    (f : G →* D18) (hf : Function.Surjective f)
    (hL : PairObstructions (A := G ⧸ L) D18 targetPair)
    (hR : PairObstructions (A := G ⧸ R) D18 targetPair) : ¬ OriginalQuestion.{u,u} := by
  intro question
  rcases question (G ⧸ L) (G ⧸ R) (section_of_disjoint_axes L R hLR f hf) with h | h
  · exact noSection_of_pairObstructions hL h
  · exact noSection_of_pairObstructions hR h

private abbrev rotation : D18 := DihedralGroup.r 1
private abbrev reflection : D18 := DihedralGroup.sr 0

/-- Lift the reflection and a rotation expressed as a commutator. The latter automatically
has height zero under every homomorphism into an abelian group. -/
private theorem lifts {A : Type u} [Group A] (h : A →* Multiplicative ℤ)
    (S : Subgroup A) (f : S →* D18) (hf : Function.Surjective f) :
    ∃ x g : S, h x = 1 ∧ f x = rotation ∧ f g = reflection := by
  obtain ⟨g, hg⟩ := hf reflection
  obtain ⟨y, hy⟩ := hf (DihedralGroup.r 4)
  refine ⟨g*y*g⁻¹*y⁻¹, g, ?_, ?_, hg⟩
  · simp [mul_assoc]
  · simp only [map_mul, map_inv, hg, hy]
    decide

/-- Factor A exclusion, valid for an arbitrary ambient group and all its subgroups. -/
theorem noSection_of_base_cubes {A : Type u} [Group A] (h : A →* Multiplicative ℤ)
    (hcube : ∀ x : A, h x = 1 → x ^ 3 = 1) : ¬ IsSection D18 A := by
  rintro ⟨S, f, hf⟩
  obtain ⟨x, _, hx, hfx, _⟩ := lifts h S f hf
  have hpow : x ^ 3 = 1 := Subtype.ext (hcube x hx)
  have impossible : rotation ^ 3 = 1 := by simpa [hfx] using congrArg f hpow
  exact (by decide : rotation ^ 3 ≠ 1) impossible

/-- Factor B exclusion. A nontrivial central commutator is one of the two generators of
the same three-element group as the cube. The assumptions concern only the ambient group. -/
theorem noSection_of_shift_commutators {B : Type u} [Group B] (h : B →* Multiplicative ℤ)
    (hninth : ∀ x : B, h x = 1 → x ^ 9 = 1)
    (detect : ∀ x g : B, h x = 1 → x ^ 3 ≠ 1 → h g ≠ 1 →
      ∃ k : ℤ, let z := g^k*x*(g^k)⁻¹
        x*z*x⁻¹*z⁻¹ = x^3 ∨ x*z*x⁻¹*z⁻¹ = (x^3)⁻¹) : ¬ IsSection D18 B := by
  rintro ⟨S, f, hf⟩
  obtain ⟨x, g, hx, hfx, hfg⟩ := lifts h S f hf
  have hx3 : (x : B)^3 ≠ 1 := by
    intro he
    have he' : x^3 = 1 := Subtype.ext he
    have impossible : rotation^3 = 1 := by simpa [hfx] using congrArg f he'
    exact (by decide : rotation^3 ≠ 1) impossible
  have hg : h g ≠ 1 := by
    intro hz
    have he' : g^9 = 1 := Subtype.ext (hninth g hz)
    have impossible : reflection^9 = 1 := by simpa [hfg] using congrArg f he'
    exact (by decide : reflection^9 ≠ 1) impossible
  obtain ⟨k, hk⟩ := detect x g hx hx3 hg
  let z : S := g^k*x*(g^k)⁻¹
  have rotation_comm : ∀ t : D18,
      rotation*(t*rotation*t⁻¹)*rotation⁻¹*(t*rotation*t⁻¹)⁻¹ = 1 := by decide
  have hc : f (x*z*x⁻¹*z⁻¹) = 1 := by
    simpa only [z, map_mul, map_inv, map_zpow, hfx] using rotation_comm (f g ^ k)
  rcases hk with hk | hk
  · have he : x*z*x⁻¹*z⁻¹ = x^3 := Subtype.ext hk
    rw [he, map_pow, hfx] at hc
    exact (by decide : rotation^3 ≠ 1) hc
  · have he : x*z*x⁻¹*z⁻¹ = (x^3)⁻¹ := Subtype.ext hk
    rw [he, map_inv, map_pow, hfx] at hc
    exact (by decide : (rotation^3)⁻¹ ≠ 1) hc

theorem negate_of_concrete_factors {A : Type u} {B : Type v} [Group A] [Group B]
    (hprod : IsSection D18 (A × B)) (hA : ¬ IsSection D18 A) (hB : ¬ IsSection D18 B) :
    ¬ OriginalQuestion.{u,v} := by
  intro h
  exact (h A B hprod).elim hA hB

end Kovacs823
