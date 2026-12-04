import KovacsForm
import KovacsGroups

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
