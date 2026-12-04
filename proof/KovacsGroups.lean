import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Data.Finsupp.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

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
