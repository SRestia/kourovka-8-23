import KovacsGroups
import Mathlib.GroupTheory.Solvable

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
