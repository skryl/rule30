import Rule30.DoubleTapePentPrimePersistence
import Rule30.DoubleTapePentTable

/-!
A full arithmetic pass returns to the same physical station. The
incoming state consists of the delayed bit and carry, and the two
bits remain available to an arbitrary following stationary command.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Prime
open Two.Feedback Routing.Op
open Five.Guarded (after_after)
set_option Elab.async false

def enter (q : Reg) := Pent.label (packet q)
def exit (q : Reg) := Pent.decode (packet q)
def margin (k n : Nat) := 404+drift k*n
def period (k n : Nat) := 5836+cost k*n
def make (k : Nat) (d : Bool) (xs : Word) (y : Row) :=
  unpack (tape k d xs (Pent.supply (margin k xs.length) y))
def stage (k : Nat) (x : Row) (n : Nat) := advance k n (port x 41)
def Installed (k : Nat) (d : Bool) (xs : Word) (x y : Row) (q : Reg) :=
  Down x (make k d xs y) ∧ Mode x (enter q)

def date (k n : Nat) := 533+ticks k*n+(14+gap k)
def cut (k n : Nat) := 781+cells k*n+(20+2*gap k)
def site (k n : Nat) := (date k n:Int)-cut k n-1
def edit (k : Nat) (x : Row) (i : Nat) :=
  Recurrent.toggle (run x (date k i)) (site k i)

variable {k n : Nat} {x y : Row} {q : Reg} {d b : Bool} {xs ys : Word}

theorem exit_zero (q : Reg) : exit q=0 ↔ q=empty := by
  rcases q with ⟨a,b⟩;decide +revert +kernel

theorem schedule (k n : Nat) :
    533+ticks k*n+(455+Quad.time (margin k n))=period k n ∧
    781+cells k*n+(611+Quad.cells (margin k n))=period k n := by
  rw [(lengths k).1]
  unfold Quad.time Quad.cells margin period cost
  simp only [Nat.add_mul,Nat.mul_assoc]
  omega

theorem address (k n : Nat) :
    date k n<cut k n ∧ date k n+78=533+ticks k*(n+1) ∧
    cut k n+114=781+cells k*(n+1) := by
  have e : cells k*n=ticks k*n+drift k*n := by rw [(lengths k).1,Nat.add_mul]
  rw [date,cut,Nat.mul_succ,Nat.mul_succ]
  unfold cells ticks at *
  omega

theorem make_pins (k : Nat) (d : Bool) (xs : Word) (a : Pins x n y) :
    Pins (make k d xs x) (period k xs.length+n) (make k d xs y) := by
  rw [show period k xs.length+n=779+(cells k*xs.length+(613+Quad.cells (margin k xs.length)+n))
    by have := (schedule k xs.length).2;omega]
  exact unpack.pins (tape_pins k d xs (Pent.supply.pins _ a))

theorem Installed.start (a : Installed k d xs x y q) :
    Live k d xs (port x 41) (Pent.supply (margin k xs.length) y) q := by
  have z := release (y:=tape k d xs (Pent.supply (margin k xs.length) y)) a.1 a.2
  rw [enter,unlabel] at z
  exact z

theorem Installed.split (a : Installed k d (ys++xs) x y q) :
    Live k d xs (stage k x ys.length)
      (Pent.supply (margin k (ys++xs).length) y) (finish d ys q) := a.start.split

theorem Installed.send (a : Installed k d xs x y q) :
    Down (run x (period k xs.length)) y ∧
    Mode (run x (period k xs.length)) (exit (finish d xs q)) := by
  have z := Pent.send (q:=exit (finish d xs q)) (x:=stage k x xs.length)
    (d:=margin k xs.length) (y:=y) (by rw [exit,encode_decode];exact a.start.chain)
  dsimp only at z
  rw [stage,advance,at533,after_after,after_after,←Nat.add_assoc 533,←Nat.add_assoc 781,
    (schedule k xs.length).1,(schedule k xs.length).2,←Three.Cards.run_after] at z
  exact z

theorem write_eq (k n : Nat) (x : Row) :
    (Front.Receiver.cell k).written (stage k x n)=
      Five.Guarded.after x (date k n) (cut k n) := by
  rw [Front.Cell.written_eq,stage,advance,at533,after_after,after_after,
    ←Nat.add_assoc 533,←Nat.add_assoc 781]
  rfl

theorem Installed.pin (a : Installed k d (ys++b::xs) x y q) :
    run x (date k ys.length) (site k ys.length)=digit b (finish d ys q) := by
  have z := (a.split (xs:=b::xs) (ys:=ys)).gate.pins.2
  rw [outputBit,write_eq,Five.Guarded.after,shift,Ruler.frame,
    show -1+ -(cut k ys.length:Int)+date k ys.length=site k ys.length by unfold site;omega] at z
  exact z

theorem single (k n : Nat) (x : Row) (j : Int) :
    edit k x n j≠run x (date k n) j ↔ j=site k n := Recurrent.toggle_one _ _ _

theorem edit_eq (k n : Nat) (x : Row) :
    (Front.Receiver.cell k).edit (stage k x n)=
      Five.Guarded.after (edit k x n) 0 (cut k n-date k n) := by
  have e := (address k n).1
  funext j
  rw [Front.Cell.edit,write_eq,edit]
  simp only [Five.Guarded.after,shift,Ruler.frame,run,Int.ofNat_zero,Int.add_zero,
    Recurrent.toggle,site]
  rw [show j+ -↑(cut k n-date k n:Nat)=j+ -(cut k n:Int)+date k n by omega]
  split
  · rw [if_pos (by omega)]
  rw [if_neg (by omega)]

theorem room (k i j : Nat) :
    let n := i+(j+1)
    let a := margin k n
    let t := period k n-date k i
    date k i+t=period k n ∧
    0+(78+(ticks k*j+(455+Quad.time a)))=t ∧
    cut k i-date k i+(114+(cells k*j+(611+Quad.cells a)))=t := by
  dsimp only
  obtain ⟨h,r,s⟩ := address k i
  obtain ⟨p,z⟩ := schedule k (i+(j+1))
  rw [Nat.mul_add,Nat.mul_succ] at p z
  rw [Nat.mul_succ] at r s
  omega

theorem Installed.returned (a : Installed k d (ys++b::xs) x y q) :
    let z := run (edit k x ys.length) (period k (ys++b::xs).length-date k ys.length)
    Down z y ∧ Mode z (exit (finish d (ys++(!b)::xs) q)) := by
  let r := margin k (ys++b::xs).length
  let z := (Front.Receiver.cell k).edit (stage k x ys.length)
  have h : Live k d xs (Recurrent.frame z 6) (Pent.supply r y) (next d (!b) (finish d ys q)) :=
    (a.split (ys:=ys) (xs:=b::xs)).switched
  have e := Pent.send (q:=exit (finish d (ys++(!b)::xs) q)) (x:=advance k xs.length (Recurrent.frame z 6))
    (d:=r) (y:=y) (by rw [exit,encode_decode,finish_append,finish];exact h.chain)
  have u := (room k ys.length xs.length).2
  dsimp only [z,r] at e
  rw [advance,edit_eq,Three.Cards.recurrent_after,after_after,after_after,after_after,
    show 13*6=78 by rfl,show 19*6=114 by rfl,List.length_append,List.length_cons,u.1,u.2,
    ←Three.Cards.run_after] at e
  rw [List.length_append,List.length_cons]
  exact e

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Prime
