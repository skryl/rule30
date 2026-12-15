import Rule30.CompassBellApertureSevenShoalOrbit
import Rule30.WatchMachine

/-!
The western period of the command machine fits the two rim labels.
Ten time phases and 155 spatial residues repeat together in 310
steps of the moving boundary.
-/
namespace Rule30.Watched.Control.Seven.Edge.Shoal
open Well (Time)

def west (t : Time) (i : Int) := ground t.val ((↑t.val+1-i)%155).toNat
def later (t : Time) : Time := ⟨(t.val+1)%310,by omega⟩

theorem modGround (t j : Nat) : ground t (j%155)=ground t j := by
  have e (a k : Nat) : ground t (a+155*k)=ground t a := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ,←Nat.add_assoc]
      rw [ground,field,periodic]
      exact ih
  have u := e (j%155) (j/155)
  rw [Nat.mod_add_div] at u
  exact u.symm

theorem extend (t j : Nat) :
    localRule (ground t (j+2)) (ground t (j+1)) (ground t j)=ground (t+1) (j+1) := by
  have a : ground t (j+2)=localRule (ground (t+1) (j+1)) (ground t (j+1)) (ground t j) := by
    have b := congrArg Prod.fst (backward t (j+1))
    have e := congrArg Prod.snd (backward t j)
    change (Control.field t (j+1)).snd=ground t j at e
    simp only [push,e] at b
    exact b
  rw [a]
  cases ground (t+1) (j+1) <;> cases ground t (j+1) <;> cases ground t j <;> rfl

theorem steady (t : Time) (i : Int) : step (west t) (i-1)=west (later t) i := by
  let j := ((↑t.val+1-i)%155).toNat
  have e : ground (later t).val=ground (t.val+1) := by
    funext n
    simp only [later,ground,Control.field,show (t.val+1)%310%10=(t.val+1)%10 by omega]
  rw [step,west,west,west,west,e]
  rw [show ((↑t.val+1-(i-1-1))%155).toNat=(j+2)%155 by unfold j;omega,
    show ((↑t.val+1-(i-1))%155).toNat=(j+1)%155 by unfold j;omega,
    show ((↑(later t).val+1-i)%155).toNat=(j+1)%155 by simp only [j,later];omega,
    Int.sub_add_cancel,modGround t (j+2),modGround t (j+1),modGround (t.val+1) (j+1)]
  exact extend t.val j

def control : Field := ⟨west,later,steady,.watch⟩

end Rule30.Watched.Control.Seven.Edge.Shoal
