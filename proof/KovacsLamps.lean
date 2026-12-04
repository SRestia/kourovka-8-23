import KovacsGeneration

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
