import KovacsInstance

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
