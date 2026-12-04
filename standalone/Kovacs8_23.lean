import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Data.Finsupp.SMul
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Finsupp.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Solvable

-- From proof/Kovacs823.lean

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

-- From proof/KovacsForm.lean

/-! A signed alternating form on the finitely supported sequences over the field of three elements. -/

namespace KovacsForm

noncomputable section
open BigOperators

abbrev F := ZMod 3
abbrev V := ℤ →₀ F

def sign (n : ℤ) : F := if Even n then 1 else -1

@[simp] theorem sign_zero : sign 0 = 1 := by simp [sign]
@[simp] theorem sign_one : sign 1 = -1 := by norm_num [sign]
theorem sign_add (n m : ℤ) : sign (n + m) = sign n * sign m := by
  by_cases hn : Even n <;> by_cases hm : Even m <;> simp [sign, Int.even_add, hn, hm]

theorem sign_ne_zero (n : ℤ) : sign n ≠ 0 := by
  by_cases h : Even n <;> simp [sign, h]

def shift (n : ℤ) : V →+ V := Finsupp.mapDomain.addMonoidHom (n + ·)

@[simp] theorem shift_single (n i : ℤ) (a : F) :
    shift n (Finsupp.single i a) = Finsupp.single (n+i) a := Finsupp.mapDomain_single

@[simp] theorem shift_zero (v : V) : shift 0 v = v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single i x => simp

theorem shift_add (n m : ℤ) (v : V) : shift (n+m) v = shift n (shift m v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single i x => simp [add_assoc]

def chi : V →+ F := Finsupp.liftAddHom fun i => AddMonoidHom.mulLeft (sign i)

@[simp] theorem chi_single (i : ℤ) (a : F) : chi (Finsupp.single i a) = sign i * a :=
  Finsupp.liftAddHom_apply_single _ _ _

theorem chi_single_zero : chi (Finsupp.single 0 1) = 1 := by simp

theorem chi_shift (n : ℤ) (v : V) : chi (shift n v) = sign n * chi v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy, mul_add]
  | single i x => simp [sign_add, mul_assoc]

private def center (n : ℕ) := (n+4).factorial
private def mark (n : ℕ) : ℤ := (center n : ℤ) + (n.unpair.1 : ℕ)
private def spike (x : ℤ) : F := by
  classical exact if ∃ n : ℕ, mark n = x then 1 else 0

private def triangle (i j : ℤ) : F := if i < j then sign i * spike (j-i) else 0
private def kernel (i j : ℤ) : F := triangle i j - triangle j i

private def row (i : ℤ) : V →+ F :=
  Finsupp.liftAddHom fun j => AddMonoidHom.mulLeft (triangle i j)

private def raw : V →+ V →+ F := Finsupp.liftAddHom fun i =>
  { toFun := fun a => (AddMonoidHom.mulLeft a).comp (row i)
    map_zero' := by apply AddMonoidHom.ext; intro v; exact zero_mul _
    map_add' := by intro a b; apply AddMonoidHom.ext; intro v; exact add_mul a b _ }

def form : V →+ V →+ F := raw - raw.flip

@[simp] theorem form_self (v : V) : form v v = 0 := by simp [form]

private theorem raw_single (i j : ℤ) (a b : F) :
    raw (Finsupp.single i a) (Finsupp.single j b) = a * (triangle i j * b) := by
  unfold raw
  rw [Finsupp.liftAddHom_apply_single]
  change a * (row i (Finsupp.single j b)) = _
  unfold row
  rw [Finsupp.liftAddHom_apply_single]
  rfl

private theorem form_single (i j : ℤ) (a b : F) :
    form (Finsupp.single i a) (Finsupp.single j b) = a * b * kernel i j := by
  simp [form, raw_single, kernel]
  ring

private theorem shifted_sum (n : ℤ) (v : V) :
    shift n v = ∑ i ∈ v.support, Finsupp.single (n+i) (v i) := by
  conv_lhs => rw [← Finsupp.sum_single v]
  simp [Finsupp.sum]

private theorem form_sum (n m : ℤ) (v w : V) :
    form (shift n v) (shift m w) =
      ∑ i ∈ v.support, ∑ j ∈ w.support, v i * w j * kernel (n+i) (m+j) := by
  rw [shifted_sum n, shifted_sum m]
  simp only [map_sum, AddMonoidHom.finsetSum_apply, form_single]
  rw [Finset.sum_comm]

private theorem triangle_shift (n i j : ℤ) :
    triangle (n+i) (n+j) = sign n * triangle i j := by
  by_cases h : i < j
  · simp [triangle, h, sign_add, mul_assoc]
  · simp [triangle, h]

private theorem kernel_shift (n i j : ℤ) :
    kernel (n+i) (n+j) = sign n * kernel i j := by
  simp [kernel, triangle_shift, mul_sub]

theorem form_shift (n : ℤ) (v w : V) :
    form (shift n v) (shift n w) = sign n * form v w := by
  have h := form_sum 0 0 v w
  simp only [shift_zero, zero_add] at h
  rw [form_sum, h, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [kernel_shift]
  ring

private theorem center_lt (n : ℕ) : n + 4 ≤ center n := Nat.self_le_factorial _

private theorem center_gap (n : ℕ) : center n + n + (n+1) < center (n+1) := by
  have h := center_lt n
  change center n + n + (n+1) < (n+5) * center n
  nlinarith [Nat.zero_le (n * center n)]

private theorem center_sep (i j : ℕ) (h : i < j) : center i + i + j < center j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hgap := center_gap j
    by_cases hij : i = j
    · subst i
      exact hgap
    · have := ih (by omega)
      omega

private theorem spike_window (n : ℕ) (x : ℤ)
    (hlo : (center n : ℤ) - n ≤ x) (hhi : x ≤ (center n : ℤ) + n) :
    spike x = if x = mark n then 1 else 0 := by
  classical
  by_cases he : x = mark n
  · simp [spike, he]
  · have hn : ¬ ∃ m : ℕ, mark m = x := by
      rintro ⟨m, hm⟩
      obtain hlt | rfl | hgt := lt_trichotomy m n
      · have hsep := center_sep m n hlt
        have hb := Nat.unpair_left_le m
        unfold mark at hm
        omega
      · exact he hm.symm
      · have hsep := center_sep n m hgt
        unfold mark at hm
        omega
    simp [spike, he, hn]

private theorem isolated_term (b c d : ℤ) (hbc : b ≤ c) (hd : 0 < d) :
    ∃ k : ℤ, 0 < k ∧ ∀ i j : ℤ, b ≤ i → i ≤ c → b ≤ j → j ≤ c →
      kernel i (k*d+j) = if i = b ∧ j = c then sign b else 0 := by
  let h := (c-b).toNat
  let e := d.toNat
  let n := Nat.pair h e
  have hh : (h : ℤ) = c-b := by dsimp [h]; omega
  have hed : (e : ℤ) = d := by dsimp [e]; omega
  have he : 0 < e := by omega
  have he' : e ≤ n := Nat.right_le_pair _ _
  have hh' : h ≤ n := Nat.left_le_pair _ _
  have hdiv : e ∣ center n := Nat.dvd_factorial he (by omega)
  obtain ⟨k, hk⟩ := hdiv
  have hc := center_lt n
  have hkpos : 0 < k := by
    by_contra! hnk
    have : k = 0 := by omega
    simp [this] at hk
    omega
  have hkd : (k : ℤ)*d = center n := by
    rw [← hed, mul_comm, ← Nat.cast_mul, ← hk]
  have hm : mark n = (center n : ℤ) + (c-b) := by
    unfold mark
    simp only [n, Nat.unpair_pair]
    rw [hh]
  refine ⟨k, by exact_mod_cast hkpos, ?_⟩
  intro i j hbi hic hbj hjc
  rw [hkd]
  have hij : i < (center n : ℤ) + j := by omega
  have hsp := spike_window n ((center n : ℤ) + j - i) (by omega) (by omega)
  rw [hm] at hsp
  simp only [kernel, triangle, if_pos hij, if_neg (not_lt.mpr hij.le), sub_zero, hsp]
  by_cases hpair : i = b ∧ j = c
  · obtain ⟨rfl, rfl⟩ := hpair
    simp [show (center n : ℤ) + j - i = center n + (j-i) by omega]
  · have : (center n : ℤ) + j - i ≠ center n + (c-b) := by omega
    simp [this, hpair]

theorem exists_shift (v : V) (hv : v ≠ 0) (d : ℤ) (hd : 0 < d) :
    ∃ k : ℤ, 0 < k ∧ form v (shift (k*d) v) ≠ 0 := by
  classical
  have hs : v.support.Nonempty := Finsupp.support_nonempty_iff.mpr hv
  let b := v.support.min' hs
  let c := v.support.max' hs
  have hb : b ∈ v.support := Finset.min'_mem _ _
  have hc : c ∈ v.support := Finset.max'_mem _ _
  have lower : ∀ i ∈ v.support, b ≤ i := fun i hi => Finset.min'_le _ _ hi
  have upper : ∀ i ∈ v.support, i ≤ c := fun i hi => Finset.le_max' _ _ hi
  obtain ⟨k, hk, hterm⟩ := isolated_term b c d (lower c hc) hd
  refine ⟨k, hk, ?_⟩
  have hsum := form_sum 0 (k*d) v v
  simp only [shift_zero, zero_add] at hsum
  rw [hsum]
  have heq : (∑ i ∈ v.support, ∑ j ∈ v.support, v i * v j * kernel i (k*d+j)) =
      ∑ i ∈ v.support, ∑ j ∈ v.support, if i = b then
        (if j = c then v b * v c * sign b else 0) else 0 := by
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [hterm _ _ (lower i hi) (upper i hi) (lower j hj) (upper j hj)]
    by_cases hi' : i = b <;> by_cases hj' : j = c <;> simp [hi', hj']
  rw [heq]
  have hrow (i : ℤ) :
      (∑ j ∈ v.support, if i = b then (if j = c then v b * v c * sign b else 0) else 0) =
      if i = b then v b * v c * sign b else 0 := by
    by_cases hi : i = b <;> simp [hi, hc]
  simp_rw [hrow]
  simp only [Finset.sum_ite_eq', hb, if_true]
  exact mul_ne_zero (mul_ne_zero (Finsupp.mem_support_iff.mp hb) (Finsupp.mem_support_iff.mp hc))
    (sign_ne_zero b)

end
end KovacsForm

-- From proof/KovacsGroups.lean

noncomputable section

namespace KovacsGroups

abbrev V := ℤ →₀ ZMod 3

def red : ZMod 9 →+* ZMod 3 := ZMod.castHom (by decide : 3 ∣ 9) _

/-- The action of the integer n on the central coordinate by its parity. -/
def twist {C : Type*} [AddCommGroup C] (n : ℤ) : C →+ C :=
  if n % 2 = 0 then AddMonoidHom.id C else -(AddMonoidHom.id C)

@[simp] theorem twist_zero {C : Type*} [AddCommGroup C] (x : C) : twist 0 x = x := rfl

theorem twist_add {C : Type*} [AddCommGroup C] (n m : ℤ) (x : C) :
    twist (n+m) x = twist n (twist m x) := by
  by_cases hn : n % 2 = 0 <;> by_cases hm : m % 2 = 0
  · have h : (n+m)%2=0 := by omega
    simp [twist, hn, hm, h]
  · have h : (n+m)%2≠0 := by omega
    simp [twist, hn, hm, h]
  · have h : (n+m)%2≠0 := by omega
    simp [twist, hn, hm, h]
  · have h : (n+m)%2=0 := by omega
    simp [twist, hn, hm, h]

@[simp] theorem twist_cancel {C : Type*} [AddCommGroup C] (n : ℤ) (x : C) :
    twist n (twist (-n) x) = x := by rw [← twist_add]; simp

@[simp] theorem red_twist (n : ℤ) (x : ZMod 9) :
    red (twist n x) = twist n (red x) := by by_cases h : n%2=0 <;> simp [twist, h]

structure Data where
  shift : ℤ → V →+ V
  shift_zero : ∀ v, shift 0 v = v
  shift_add : ∀ n m v, shift (n+m) v = shift n (shift m v)
  b : V →+ V →+ ZMod 9
  b_self : ∀ v, b v v = 0
  red_b : ∀ v w, red (b v w) = 0
  b_shift : ∀ n v w, b (shift n v) (shift n w) = twist n (b v w)
  chi : V →+ ZMod 3
  chi_shift : ∀ n v, chi (shift n v) = twist n (chi v)

@[ext] structure Elem (D : Data) where
  v : V
  a : ZMod 9
  n : ℤ

variable (D : Data)

instance : Mul (Elem D) where
  mul x y := ⟨x.v + D.shift x.n y.v,
    x.a + twist x.n y.a + D.b x.v (D.shift x.n y.v), x.n + y.n⟩
instance : One (Elem D) where one := ⟨0,0,0⟩
instance : Inv (Elem D) where
  inv x := ⟨D.shift (-x.n) (-x.v), twist (-x.n) (-x.a), -x.n⟩

@[simp] theorem mul_v (x y : Elem D) : (x*y).v = x.v + D.shift x.n y.v := rfl
@[simp] theorem mul_a (x y : Elem D) :
    (x*y).a = x.a + twist x.n y.a + D.b x.v (D.shift x.n y.v) := rfl
@[simp] theorem mul_n (x y : Elem D) : (x*y).n = x.n + y.n := rfl
@[simp] theorem inv_v (x : Elem D) : x⁻¹.v = D.shift (-x.n) (-x.v) := rfl
@[simp] theorem inv_a (x : Elem D) : x⁻¹.a = twist (-x.n) (-x.a) := rfl
@[simp] theorem inv_n (x : Elem D) : x⁻¹.n = -x.n := rfl
@[simp] theorem one_v : (1 : Elem D).v = 0 := rfl
@[simp] theorem one_a : (1 : Elem D).a = 0 := rfl
@[simp] theorem one_n : (1 : Elem D).n = 0 := rfl

attribute [simp] Data.shift_zero Data.b_self

instance : Group (Elem D) where
  mul_assoc x y z := by
    ext
    · simp [D.shift_add, add_assoc]
    · simp only [mul_a, mul_n, mul_v, D.shift_add, twist_add, map_add,
        AddMonoidHom.add_apply, ← D.b_shift]
      abel
    · simp [add_assoc]
  one_mul x := by ext <;> simp
  mul_one x := by ext <;> simp
  inv_mul_cancel x := by
    ext <;> simp

def height : Elem D →* Multiplicative ℤ where
  toFun x := Multiplicative.ofAdd x.n
  map_one' := rfl
  map_mul' _ _ := rfl

def A : Subgroup (Elem D) where
  carrier := {x | red x.a = 0}
  one_mem' := by simp
  mul_mem' := by
    intro x y hx hy
    change red x.a = 0 at hx
    change red y.a = 0 at hy
    change red (x*y).a = 0
    simp [D.red_b, hx, hy]
  inv_mem' := by
    intro x hx
    change red x.a = 0 at hx
    change red x⁻¹.a = 0
    simp [hx]

def B : Subgroup (Elem D) where
  carrier := {x | red x.a = D.chi x.v}
  one_mem' := by simp
  mul_mem' := by
    intro x y hx hy
    change red x.a = D.chi x.v at hx
    change red y.a = D.chi y.v at hy
    change red (x*y).a = D.chi (x*y).v
    simp [D.red_b, hx, hy, D.chi_shift]
  inv_mem' := by
    intro x hx
    change red x.a = D.chi x.v at hx
    change red x⁻¹.a = D.chi x⁻¹.v
    simp [hx, D.chi_shift]

theorem three_v (v : V) : v+v+v=0 := by
  ext i
  change v i + v i + v i = 0
  generalize v i = u
  fin_cases u <;> decide

theorem cube_base (x : Elem D) (hx : x.n=0) :
    x^3 = ⟨0,3*x.a,0⟩ := by
  ext <;> simp [pow_succ, hx, three_v, AddMonoidHom.add_apply]
  ring

theorem comm_base (x y : Elem D) (hx : x.n=0) (hy : y.n=0) :
    x*y*x⁻¹*y⁻¹ = ⟨0,D.b x.v y.v - D.b y.v x.v,0⟩ := by
  ext <;> simp [hx, hy, AddMonoidHom.add_apply, sub_eq_add_neg]
  abel

theorem conj_vec (g x : Elem D) (hx : x.n=0) :
    (g*x*g⁻¹).v = D.shift g.n x.v := by
  simp [hx, ← D.shift_add]

def fiber : Subgroup ((A D) × (B D)) where
  carrier := {p | p.1.val.v = p.2.val.v ∧ p.1.val.n = p.2.val.n}
  one_mem' := ⟨rfl,rfl⟩
  mul_mem' := by
    intro x y hx hy
    obtain ⟨hv, hn⟩ := hx
    obtain ⟨hw, hm⟩ := hy
    change (x.1.val*y.1.val).v = (x.2.val*y.2.val).v ∧
      (x.1.val*y.1.val).n = (x.2.val*y.2.val).n
    simp [hv, hn, hw, hm]
  inv_mem' := by
    intro x hx
    obtain ⟨hv, hn⟩ := hx
    change (x.1.val)⁻¹.v = (x.2.val)⁻¹.v ∧ (x.1.val)⁻¹.n = (x.2.val)⁻¹.n
    simp [hv, hn]

def motion (n : ℤ) (a : ZMod 9) : DihedralGroup 9 :=
  if n%2=0 then .r a else .sr (-a)

theorem motion_mul (n m : ℤ) (a b : ZMod 9) :
    motion (n+m) (a+twist n b) = motion n a * motion m b := by
  by_cases hn : n%2=0 <;> by_cases hm : m%2=0
  · have h : (n+m)%2=0 := by omega
    simp [motion, twist, hn, hm, h]
  · have h : (n+m)%2≠0 := by omega
    simp [motion, twist, hn, hm, h]
    abel
  · have h : (n+m)%2≠0 := by omega
    simp [motion, twist, hn, hm, h]
    abel
  · have h : (n+m)%2=0 := by omega
    simp [motion, twist, hn, hm, h]
    abel

def projection : fiber D →* DihedralGroup 9 where
  toFun p := motion p.val.2.val.n (p.val.2.val.a-p.val.1.val.a)
  map_one' := by rfl
  map_mul' x y := by
    obtain ⟨hv, hn⟩ := x.property
    obtain ⟨hw, _⟩ := y.property
    change motion (x.val.2.val.n + y.val.2.val.n)
      ((x.val.2.val*y.val.2.val).a-(x.val.1.val*y.val.1.val).a) = _
    rw [← motion_mul]
    apply congrArg
    simp [hv, hn, hw]
    abel

theorem projection_surjective (hchi : Function.Surjective D.chi) :
    Function.Surjective (projection D) := by
  intro d
  have lift (n : ℤ) (a : ZMod 9) : ∃ p : fiber D, projection D p = motion n a := by
    obtain ⟨v, hv⟩ := hchi (red a)
    let x : A D := ⟨⟨v,0,n⟩, map_zero red⟩
    let y : B D := ⟨⟨v,a,n⟩, hv.symm⟩
    refine ⟨⟨(x,y), ⟨rfl,rfl⟩⟩, ?_⟩
    change motion n (a-0) = motion n a
    rw [sub_zero]
  cases d with
  | r a => exact lift 0 a
  | sr a => simpa [motion] using lift 1 (-a)

/-- Explicit witnesses for being a section, in the same format as Kovacs823.IsSection. -/
theorem product_section (hchi : Function.Surjective D.chi) :
    ∃ S : Subgroup ((A D) × (B D)), ∃ p : S →* DihedralGroup 9,
      Function.Surjective p :=
  ⟨fiber D, projection D, projection_surjective D hchi⟩

end KovacsGroups

end

-- From proof/KovacsInstance.lean

/-! The two solvable factors use the same alternating cocycle.
On the central coordinate, half the form followed by the inclusion of
the subgroup of order three in ℤ/9 is multiplication by six. -/

namespace KovacsInstance

noncomputable section

private def halfIntoNine : ZMod 3 →+ ZMod 9 where
  toFun x := 6 * (x.val : ZMod 9)
  map_zero' := by decide
  map_add' := by decide

private def cocycle : KovacsGroups.V →+ KovacsGroups.V →+ ZMod 9 where
  toFun v := halfIntoNine.comp (KovacsForm.form v)
  map_zero' := by ext w; simp
  map_add' v w := by ext u; simp

private theorem cocycle_apply (v w : KovacsGroups.V) :
    cocycle v w = halfIntoNine (KovacsForm.form v w) := rfl

def model : KovacsGroups.Data where
  shift := KovacsForm.shift
  shift_zero := KovacsForm.shift_zero
  shift_add := KovacsForm.shift_add
  b := cocycle
  b_self v := by rw [cocycle_apply, KovacsForm.form_self, map_zero]
  red_b v w := by
    have h : ∀ x : ZMod 3, KovacsGroups.red (halfIntoNine x) = 0 := by decide
    exact h (KovacsForm.form v w)
  b_shift n v w := by
    rw [cocycle_apply, cocycle_apply, KovacsForm.form_shift]
    by_cases hn : n % 2 = 0 <;>
      simp [KovacsForm.sign, Int.even_iff, KovacsGroups.twist, hn]
  chi := KovacsForm.chi
  chi_shift n v := by
    rw [KovacsForm.chi_shift]
    by_cases hn : n % 2 = 0 <;>
      simp [KovacsForm.sign, Int.even_iff, KovacsGroups.twist, hn]

theorem chi_surjective : Function.Surjective model.chi := by
  intro x
  exact ⟨Finsupp.single 0 x, by change KovacsForm.chi _ = x; simp⟩

private theorem form_swap (v w : KovacsGroups.V) :
    KovacsForm.form w v = -KovacsForm.form v w := by
  have h := KovacsForm.form_self (v+w)
  simp only [map_add, AddMonoidHom.add_apply, KovacsForm.form_self, zero_add, add_zero] at h
  rw [eq_neg_iff_add_eq_zero]
  simpa [add_comm] using h

theorem detect (v : KovacsGroups.V) (hv : v ≠ 0) (d : ℤ) (hd : 0 < d) :
    ∃ k : ℤ, model.b v (model.shift (k*d) v) -
      model.b (model.shift (k*d) v) v ≠ 0 := by
  obtain ⟨k, _, hk⟩ := KovacsForm.exists_shift v hv d hd
  refine ⟨k, ?_⟩
  change halfIntoNine (KovacsForm.form v _) - halfIntoNine (KovacsForm.form _ v) ≠ 0
  rw [form_swap (v := v)]
  have h : ∀ x : ZMod 3, x ≠ 0 → halfIntoNine x - halfIntoNine (-x) ≠ 0 := by decide
  exact h _ hk

end
end KovacsInstance

-- From proof/KovacsExclude.lean

namespace KovacsExclude
open Kovacs823 KovacsGroups

variable (D : KovacsGroups.Data)

theorem infinite_A : Infinite (A D) := by
  let p : ℤ → A D := fun n => ⟨⟨0,0,n⟩, map_zero red⟩
  exact Infinite.of_injective p fun _ _ h => congrArg (fun x : A D => x.val.n) h

theorem infinite_B : Infinite (B D) := by
  let p : ℤ → B D := fun n => ⟨⟨0,0,n⟩, by change red 0 = D.chi 0; simp⟩
  exact Infinite.of_injective p fun _ _ h => congrArg (fun x : B D => x.val.n) h

private theorem red_zero_cube : ∀ a : ZMod 9, red a = 0 → 3*a = 0 := by decide
private theorem cube_cube : ∀ a : ZMod 9, 3*(3*a) = 0 := by decide
private theorem central_choices : ∀ a c : ZMod 9, 3*a ≠ 0 → red c = 0 → c ≠ 0 →
    c = 3*a ∨ c = -(3*a) := by decide

theorem exclude_A : ¬ IsSection D18 (A D) := by
  apply noSection_of_base_cubes ((height D).comp (A D).subtype)
  intro x hx
  change x.val.n = 0 at hx
  apply Subtype.ext
  change x.val^3 = 1
  rw [cube_base D x.val hx, red_zero_cube x.val.a x.property]
  rfl

private theorem base_ninth (x : Elem D) (hx : x.n=0) : x^9 = 1 := by
  rw [show 9 = 3*3 by decide, pow_mul, cube_base D x hx, cube_base D _ rfl, cube_cube]
  rfl

private theorem power_height (g : Elem D) (k : ℤ) : (g^k).n = k*g.n := by
  have h := congrArg Multiplicative.toAdd ((height D).map_zpow g k)
  change (g^k).n = _ at h
  simpa [height] using h

/-- Positivity of the step in the sparse form lemma can be exchanged for a signed conjugating
power when the group element has negative height. -/
private theorem signed_detection
    (detect : ∀ v : V, v ≠ 0 → ∀ d : ℤ, 0 < d → ∃ k : ℤ,
      D.b v (D.shift (k*d) v) - D.b (D.shift (k*d) v) v ≠ 0)
    (v : V) (hv : v ≠ 0) (d : ℤ) (hd : d ≠ 0) : ∃ k : ℤ,
      D.b v (D.shift (k*d) v) - D.b (D.shift (k*d) v) v ≠ 0 := by
  by_cases hp : 0 < d
  · exact detect v hv d hp
  · obtain ⟨k, hk⟩ := detect v hv (-d) (by omega)
    exact ⟨-k, by simpa only [neg_mul, mul_neg] using hk⟩

theorem exclude_B
    (detect : ∀ v : V, v ≠ 0 → ∀ d : ℤ, 0 < d → ∃ k : ℤ,
      D.b v (D.shift (k*d) v) - D.b (D.shift (k*d) v) v ≠ 0) :
    ¬ IsSection D18 (B D) := by
  apply noSection_of_shift_commutators ((height D).comp (B D).subtype)
  · intro x hx
    exact Subtype.ext (base_ninth D x.val hx)
  intro x g hx hcube hg
  change x.val.n = 0 at hx
  change g.val.n ≠ 0 at hg
  have hc : 3*x.val.a ≠ 0 := by
    intro h
    apply hcube
    apply Subtype.ext
    change x.val^3 = 1
    rw [cube_base D x.val hx, h]
    rfl
  have hv : x.val.v ≠ 0 := by
    intro h
    apply hc
    apply red_zero_cube
    have hxmem : red x.val.a = D.chi x.val.v := x.property
    simpa [h] using hxmem
  obtain ⟨k, hk⟩ := signed_detection D detect x.val.v hv g.val.n hg
  refine ⟨k, ?_⟩
  let z : Elem D := g.val^k*x.val*(g.val^k)⁻¹
  have hz : z.n = 0 := by simp [z, hx]
  have hzv : z.v = D.shift (k*g.val.n) x.val.v := by
    rw [show z.v = ((g.val^k)*x.val*(g.val^k)⁻¹).v by rfl, conj_vec D _ _ hx, power_height]
  let c := D.b x.val.v z.v - D.b z.v x.val.v
  have hcn : c ≠ 0 := by simpa only [c, hzv] using hk
  have hcr : red c = 0 := by simp [c, D.red_b]
  have hcomm : x.val*z*x.val⁻¹*z⁻¹ = ⟨0,c,0⟩ := comm_base D _ _ hx hz
  rcases central_choices x.val.a c hc hcr hcn with h | h
  · left
    apply Subtype.ext
    change x.val*z*x.val⁻¹*z⁻¹ = x.val^3
    rw [hcomm, cube_base D x.val hx, h]
  · right
    apply Subtype.ext
    change x.val*z*x.val⁻¹*z⁻¹ = (x.val^3)⁻¹
    rw [hcomm, cube_base D x.val hx, h]
    ext <;> simp

end KovacsExclude

-- From proof/KovacsFinal.lean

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

-- From proof/KovacsOriginalAudit.lean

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

-- From proof/KovacsSolvable.lean

namespace KovacsGroups
namespace Solvability

variable (D : Data)

/-- On the kernel of the height character, the vector coordinate adds without a shift. -/
private def vector : (height D).ker →* Multiplicative V where
  toFun x := Multiplicative.ofAdd x.val.v
  map_one' := rfl
  map_mul' x y := by
    have hx : x.val.n = 0 := x.property
    change x.val.v + D.shift x.val.n y.val.v = x.val.v + y.val.v
    rw [hx, D.shift_zero]

private theorem innermost_comm (x y : (vector D).ker) : x*y = y*x := by
  have hxn : x.val.val.n = 0 := x.val.property
  have hyn : y.val.val.n = 0 := y.val.property
  have hxv : x.val.val.v = 0 := x.property
  have hyv : y.val.val.v = 0 := y.property
  apply Subtype.ext
  apply Subtype.ext
  change x.val.val*y.val.val = y.val.val*x.val.val
  ext <;> simp [hxn, hyn, hxv, hyv, add_comm]

theorem ambient_solvable : Group.IsSolvable (Elem D) := by
  let _ : Group.IsSolvable (vector D).ker := Group.isSolvable_of_comm (innermost_comm D)
  let _ : Group.IsSolvable (height D).ker :=
    Group.isSolvable_of_ker_le_range (vector D).ker.subtype (vector D) (by simp)
  exact Group.isSolvable_of_ker_le_range (height D).ker.subtype (height D) (by simp)

theorem solvable_factors : Group.IsSolvable (A D) ∧ Group.IsSolvable (B D) := by
  let _ := ambient_solvable D
  exact ⟨inferInstance, inferInstance⟩

end Solvability
end KovacsGroups

-- From proof/KovacsGeneration.lean

namespace KovacsGeneration
open KovacsGroups
open KovacsInstance (model)

noncomputable section

abbrev G := Elem model
private abbrev unitLamp : V := Finsupp.single 0 1
def lamp (u : ZMod 9) : G := ⟨unitLamp, u, 0⟩
def time (n : ℤ) : G := ⟨0,0,n⟩
def central (c : ZMod 9) : G := ⟨0,c,0⟩
def generated (u : ZMod 9) : Subgroup G := Subgroup.closure {lamp u, time 1}

theorem lamp_mem (u : ZMod 9) : lamp u ∈ generated u := Subgroup.subset_closure (by simp)
theorem time_one_mem (u : ZMod 9) : time 1 ∈ generated u := Subgroup.subset_closure (by simp)

def timeHom : Multiplicative ℤ →* G where
  toFun n := time n.toAdd
  map_one' := rfl
  map_mul' x y := by ext <;> simp [time]

theorem time_mem (u : ZMod 9) (n : ℤ) : time n ∈ generated u := by
  have he : time n = time 1 ^ n := by
    change timeHom (Multiplicative.ofAdd n) = timeHom (Multiplicative.ofAdd 1) ^ n
    rw [← map_zpow]
    apply congrArg timeHom
    change n = n • (1:ℤ)
    simp
  rw [he]
  exact (generated u).zpow_mem (time_one_mem u) _

private theorem central_all (T : Subgroup G) {c : ZMod 9} (hc : c ≠ 0)
    (hr : red c = 0) (ht : central c ∈ T) :
    ∀ a, red a = 0 → central a ∈ T := by
  have hall : ∀ u v : ZMod 9, u ≠ 0 → red u = 0 → red v = 0 →
      v=0 ∨ v=u ∨ v = -u := by decide
  intro a ha
  rcases hall c a hc hr ha with rfl | rfl | rfl
  · exact T.one_mem
  · exact ht
  · have he : central (-c) = (central c)⁻¹ := by ext <;> simp [central]
    exact he ▸ T.inv_mem ht

private theorem assembly (u : ZMod 9) (S : Subgroup G)
    (hsub : generated u ≤ S)
    (hvector : ∀ v : V, ∃ x ∈ generated u, x.v=v ∧ x.n=0)
    (same_red : ∀ x ∈ S, ∀ y ∈ S, x.v=y.v → red x.a = red y.a)
    (hcenter : ∀ c, red c=0 → central c ∈ generated u) : generated u = S := by
  apply le_antisymm hsub
  intro x hx
  obtain ⟨y, hy, hyv, hyn⟩ := hvector x.v
  let w := y * time x.n
  have hw : w ∈ generated u := (generated u).mul_mem hy (time_mem _ _)
  have hwv : w.v = x.v := by simp [w, time, hyv]
  have hwn : w.n = x.n := by simp [w, time, hyn]
  have ha : red (x.a - w.a) = 0 := by
    rw [map_sub, same_red x hx w (hsub hw) hwv.symm, sub_self]
  have he : x = central (x.a - w.a) * w := by ext <;> simp [central, hwv, hwn]
  exact he ▸ (generated u).mul_mem (hcenter _ ha) hw

private theorem A_center (hvector : ∀ v : V, ∃ x ∈ generated 0, x.v=v ∧ x.n=0) :
    ∀ c, red c=0 → central c ∈ generated 0 := by
  have he : unitLamp ≠ 0 := by simp [unitLamp]
  obtain ⟨k, hk⟩ := KovacsInstance.detect unitLamp he 1 (by decide)
  obtain ⟨y, hy, hyv, hyn⟩ := hvector (model.shift (k*1) unitLamp)
  let c := model.b unitLamp y.v - model.b y.v unitLamp
  have hnc : c ≠ 0 := by simpa only [c, hyv] using hk
  apply central_all _ hnc (by simp [c, model.red_b])
  have eqn : (lamp 0)*y*(lamp 0)⁻¹*y⁻¹ = central c := comm_base model _ _ rfl hyn
  exact eqn ▸ (generated 0).mul_mem ((generated 0).mul_mem
    ((generated 0).mul_mem (lamp_mem 0) hy) ((generated 0).inv_mem (lamp_mem 0)))
    ((generated 0).inv_mem hy)

private theorem B_center : ∀ c, red c=0 → central c ∈ generated 1 := by
  have he : (lamp 1)^3 = central 3 := by
    rw [cube_base model _ rfl]
    simp [lamp, central]
  exact central_all _ (by decide : (3 : ZMod 9) ≠ 0) (by decide)
    (he ▸ (generated 1).pow_mem (lamp_mem 1) 3)

theorem generate_A (hvector : ∀ v : V, ∃ x ∈ generated 0, x.v=v ∧ x.n=0) :
    generated 0 = A model := by
  apply assembly 0 _ _ hvector _ (A_center hvector)
  · apply (Subgroup.closure_le _).mpr
    rintro x (rfl | h)
    · exact map_zero red
    · obtain rfl := Set.mem_singleton_iff.mp h
      exact map_zero red
  · intro x hx y hy _
    exact (show red x.a=0 from hx).trans (show red y.a=0 from hy).symm

theorem generate_B (hvector : ∀ v : V, ∃ x ∈ generated 1, x.v=v ∧ x.n=0) :
    generated 1 = B model := by
  apply assembly 1 _ _ hvector _ B_center
  · apply (Subgroup.closure_le _).mpr
    rintro x (rfl | h)
    · change red 1 = KovacsForm.chi (Finsupp.single 0 1)
      simp
    · obtain rfl := Set.mem_singleton_iff.mp h
      change red 0 = model.chi 0
      simp
  · intro x hx y hy h
    exact (show red x.a=model.chi x.v from hx).trans
      ((congrArg model.chi h).trans (show red y.a=model.chi y.v from hy).symm)

end
end KovacsGeneration

-- From proof/KovacsLamps.lean

namespace KovacsLamps

open KovacsGroups
open KovacsInstance (model)
open KovacsGeneration

private theorem unit_at (u : ZMod 9) (i : ℤ) :
    ∃ x ∈ generated u, x.v = Finsupp.single i 1 ∧ x.n = 0 := by
  let t := time i
  refine ⟨t * lamp u * t⁻¹, (generated u).mul_mem
    ((generated u).mul_mem (time_mem u i) (lamp_mem u))
    ((generated u).inv_mem (time_mem u i)), ?_, ?_⟩
  · rw [conj_vec model _ _ rfl]
    change KovacsForm.shift i (Finsupp.single 0 1) = Finsupp.single i 1
    simp
  · simp [t, time, lamp]

/-- Lamps at all integer translates realize every finite-support vector at height zero. -/
theorem all_vectors (u : ZMod 9) (v : V) :
    ∃ x ∈ generated u, x.v = v ∧ x.n = 0 := by
  induction v using Finsupp.induction_linear with
  | zero => exact ⟨1, (generated u).one_mem, rfl, rfl⟩
  | add v w hv hw =>
    obtain ⟨x, hx, hxv, hxn⟩ := hv
    obtain ⟨y, hy, hyv, hyn⟩ := hw
    exact ⟨x*y, (generated u).mul_mem hx hy, by simp [hxn, hxv, hyv], by simp [hxn, hyn]⟩
  | single i a =>
    obtain ⟨x, hx, hxv, hxn⟩ := unit_at u i
    have cases3 : ∀ c : ZMod 3, c=0 ∨ c=1 ∨ c = -1 := by decide
    rcases cases3 a with rfl | rfl | rfl
    · exact ⟨1, (generated u).one_mem, by simp, rfl⟩
    · exact ⟨x, hx, hxv, hxn⟩
    · exact ⟨x⁻¹, (generated u).inv_mem hx, by simp [hxv, hxn], by simp [hxn]⟩

end KovacsLamps

-- From proof/KovacsFactorProperties.lean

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

theorem StandaloneKovacsQuotients : ¬ KovacsOriginalAudit.LiteralQuestion := by
  intro all
  apply Kovacs823.counterexample
  intro A B _ _ hp
  rcases all A B ((KovacsOriginalAudit.quotient_iff_epimorphism _ _).mpr hp) with h | h
  · exact Or.inl ((KovacsOriginalAudit.quotient_iff_epimorphism _ _).mp h)
  · exact Or.inr ((KovacsOriginalAudit.quotient_iff_epimorphism _ _).mp h)

#print axioms Kovacs823.counterexample
#print axioms StandaloneKovacsQuotients
#print axioms Kovacs823.explicit_generators
#print axioms Kovacs823.explicit_infinite_solvable
