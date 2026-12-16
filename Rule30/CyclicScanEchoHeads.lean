import Rule30.CyclicScanEchoDelete

/-! Each sampled bit is the actual source head after accounting
for the lengths of all preceding passes. On a separate edited copy,
suppressing the last high removes its contribution from every new tape. -/
namespace Rule30.CyclicScan.Echo
open HiddenTile Ruler
set_option Elab.async false

open CyclicBank (move beginTape)
def consumed (v : List Bool) (c : Nat → Reading) : Nat → Nat
  | 0 => v.length
  | i+1 => consumed v c i+(c i).tape.length

variable {y : Motion} {h : Int} {k : Nat} {v : List Bool}

theorem Sequence.stateAt (z : Sequence v y h k) (i : Nat) (l : i≤k) :
    let c := scan v y h (k*(encode v).length)
    move (beginTape v) (consumed v c i)=state (odd v) (c i).tape := by
  induction i with
  | zero => exact z.first
  | succ i ih =>
    dsimp only
    rw [consumed,CyclicBank.move.join,ih (by omega)]
    exact z.next i l

theorem Sequence.head (z : Sequence v y h k) (i : Nat) (l : i≤k) (a : Nat)
    (q : a<(scan v y h (k*(encode v).length) i).due.length) :
    let c := scan v y h (k*(encode v).length)
    let t := (c i).due[a]
    (move (beginTape v) (consumed v c i+a)).tape.head?=some (y t (c i).site) := by
  let c := scan v y h (k*(encode v).length)
  have e : (c i).due.map (observe y (c i).site)=(c i).tape := (z.reads i l).1
  have s : a<(c i).tape.length := by rw [←e,List.length_map];exact q
  have t := congrArg (fun w : List Bool => w[a]?) e
  dsimp only at t
  rw [List.getElem?_map,List.getElem?_eq_getElem q,List.getElem?_eq_getElem s] at t
  dsimp only
  rw [CyclicBank.move.join,z.stateAt i l,queueHead _ _ s]
  exact t.symm

theorem delete (k : Nat) (v : List Bool) (u : Input) (b : Bool)
    (p : encode v=u++[(true,b)]) (i : Nat) (l : 0<i) (f : i≤k) :
    let m := u.length+1
    let d := k*m
    let t := tap (d+m) u.length
    let c := modified ((code k).row v) (rayAt (-2) (d+m) d u.length) t
    let r := read (odd v) c (-2) d m i
    r.tape=u.flatMap (result (odd v)) ∧ r.due.map (observe c r.site)=r.tape := by
  have a : Bank (run ((code k).row v)) (-2) (k*(u.length+1)) (u++[(true,b)]) := by
    rw [code,padded.row,CyclicScan.encoded,parse,p,
      show (u++[(true,b)]).length=u.length+1 by simp]
    exact (simple _).ready
  let m := u.length+1
  have lo : m≤i*m := Nat.le_mul_of_pos_left m l
  have z := a.delete (odd v) (i*m) (tap (k*m+m) u.length) (Nat.mul_le_mul_right m f)
    (by unfold fresh tap;unfold m at *;omega)
  cases i
  · omega
  exact ⟨z.1,z.2.trans z.1.symm⟩

end Rule30.CyclicScan.Echo
