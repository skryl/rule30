import Rule30.CouplerStripeSwitchArrivalToken

/-! A slot contains a finite patch with one of two alignments.
The second uses a fixed four-tick pattern on the same exterior. -/
namespace Rule30.WriteChain.Switch.Arrival
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray Agree)
open Triple (field)

abbrev Program := Nat → Option (Input × Bool)

def sheet (a : Program) (j : Int) :=
  if j<0 then background j else
  match a (j.toNat/980) with
  | none => background j
  | some (m,d) =>
    let i := j%980-↑(shift d)
    if i<140 ∨ 388<i then background j else ray (field m) (phase d) i

structure Leading (a : Program) (n : Nat) (m : Input) (d : Bool) : Prop where
  earlier : ∀i,i<n → a i=none
  here : a n=some (m,d)

variable {a : Program} {n : Nat} {m : Input} {d : Bool}

theorem remote (h : ∀i,n≤i → a i=none) (j : Int) (v : j<0 ∨ offset n≤j) :
    sheet a j=background j := by
  unfold sheet
  split
  · rfl
  rw [h _ (by unfold offset at v;omega)]

theorem empty (h : ∀i,a i=none) : sheet a=background := by
  funext j
  exact remote (n:=0) (fun i _ => h i) j (by unfold offset;omega)

theorem small (d : Bool) : shift d≤280 := by cases d <;> decide

theorem write (h : a n=some (m,d)) (i : Int) (l : 140≤i) (u : i≤388) :
    sheet a (↑(origin n d)+i)=ray (field m) (phase d) i := by
  have v := small d
  unfold origin sheet
  rw [if_neg (by omega),show (↑(980*n+shift d:Nat)+i).toNat/980=n by omega,h]
  dsimp only
  rw [show (↑(980*n+shift d:Nat)+i)%980-↑(shift d)=i by omega,if_neg (by omega)]

theorem Leading.vacant (h : Leading a n m d) (j : Int) (z : j<↑(origin n d)+140) :
    sheet a j=background j := by
  unfold sheet
  split
  · rfl
  by_cases b : j.toNat/980<n
  · rw [h.earlier _ b]
  have v := small d
  unfold origin at z
  rw [show j.toNat/980=n by omega,h.here]
  dsimp only
  rw [if_pos (by omega)]

end Rule30.WriteChain.Switch.Arrival
