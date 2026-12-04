import Mathlib.Data.Finsupp.SMul
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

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
