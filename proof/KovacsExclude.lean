import Kovacs823
import KovacsGroups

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
