import Rule30.DoubleTapePentSerialAddReturn

/-!
A single-site intervention in either sum changes that operand as
seen by every remaining column. The second sum at the same position
always toggles. Return time and the following instruction are preserved.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.SerialAdd
open Two.Feedback Routing.Op
open Five.Add (Column)
open Five.Guarded (after_after)
set_option Elab.async false

def flip (b : Bool) (u : Column) := if b then flipY u else flipX u

namespace Layout

def write (l : Layout) (b : Bool) (x : Row) := if b then l.writeY x else l.writeX x
def delay (l : Layout) (b : Bool) := if b then 0 else 66+l.h
def width (l : Layout) (b : Bool) := if b then 0 else 96+2*l.h
def date (l : Layout) (i : Nat) (b : Bool) :=
  533+l.ticks*i+(if b then 80+l.g+l.h else 14+l.g)
def cut (l : Layout) (i : Nat) (b : Bool) :=
  781+l.cells*i+(if b then 116+2*l.g+2*l.h else 20+2*l.g)
def site (l : Layout) (i : Nat) (b : Bool) := (l.date i b:Int)-l.cut i b-1
def edit (l : Layout) (x : Row) (i : Nat) (b : Bool) :=
  Recurrent.toggle (run x (l.date i b)) (l.site i b)
def resume (l : Layout) (x : Row) (b : Bool) :=
  Five.Guarded.after (Recurrent.toggle (l.write b x) (-1)) (l.delay b) (l.width b)

variable {l : Layout} {u : Column} {x y : Row} {q : Register} {v w : Word}

theorem Ready.edited (a : l.Ready u x y q) (b : Bool) :
    l.resume x b (-1)=(!(l.writeY x (-1))) ∧
    Five.Held (Recurrent.frame (l.resume x b) 6) y (packet (next (flip b u) q)) := by
  cases b
  · have e : l.resume x false=(l.second u).written (Recurrent.frame (l.editX x) 4) := by
      rw [Front.Cell.written_eq,Three.Cards.recurrent_after,after_after]
      change Five.Guarded.after (l.editX x) (66+l.h) (96+2*l.h)=
        Five.Guarded.after (l.editX x) (13*4+(14+l.h)) (19*4+(20+2*l.h))
      rw [show 13*4+(14+l.h)=66+l.h by omega,show 19*4+(20+2*l.h)=96+2*l.h by omega]
    rw [e]
    exact a.influence
  have e : l.resume x true=l.editY x := by
    change Five.Guarded.after (l.editY x) 0 0=_
    rw [←Three.Cards.run_after];rfl
  rw [e]
  exact ⟨by rw [editY,Recurrent.toggle,if_pos rfl],a.edit_right⟩

theorem address (l : Layout) (i : Nat) (b : Bool) :
    l.date i b<l.cut i b ∧ l.date i b+l.delay b=l.date i true ∧
    l.cut i b+l.width b=l.cut i true ∧
    l.date i b+l.delay b+78=533+l.ticks*(i+1) ∧
    l.cut i b+l.width b+114=781+l.cells*(i+1) := by
  have d : l.cells*i=l.ticks*i+l.drift*i := by rw [l.lengths.1,Nat.add_mul]
  cases b <;> simp only [date,cut,delay,width,Bool.false_eq_true,if_false,if_true,Nat.mul_succ]
  all_goals unfold cells ticks at *;omega

theorem write_eq (l : Layout) (x : Row) (i : Nat) (b : Bool) :
    l.write b (l.stage x i)=Five.Guarded.after x (l.date i b) (l.cut i b) := by
  cases b <;> simp only [write,Bool.false_eq_true,if_false,if_true,writeX,writeY,stage,
    advance,at533,after_after,date,cut,Nat.add_assoc]

theorem pin (l : Layout) (x : Row) (i : Nat) (b : Bool) :
    run x (l.date i b) (l.site i b)=l.write b (l.stage x i) (-1) := by
  rw [write_eq,Five.Guarded.after,shift,Ruler.frame,site]
  congr 1 <;> omega

theorem single (l : Layout) (x : Row) (i : Nat) (b : Bool) (j : Int) :
    l.edit x i b j≠run x (l.date i b) j ↔ j=l.site i b := Recurrent.toggle_one _ _ _

theorem resume_eq (l : Layout) (x : Row) (i : Nat) (b : Bool) :
    l.resume (l.stage x i) b=Five.Guarded.after (l.edit x i b) (l.delay b)
      (l.cut i b-l.date i b+l.width b) := by
  have h := (l.address i b).1
  have e : Recurrent.toggle (l.write b (l.stage x i)) (-1)=
      Five.Guarded.after (l.edit x i b) 0 (l.cut i b-l.date i b) := by
    funext j
    rw [write_eq,edit]
    simp only [Five.Guarded.after,shift,Ruler.frame,run,Int.ofNat_zero,Int.add_zero,
      Recurrent.toggle,site]
    rw [show j+ -↑(l.cut i b-l.date i b:Nat)=j+ -(l.cut i b:Int)+l.date i b by omega]
    split
    · rw [if_pos (by omega)]
    rw [if_neg (by omega)]
  rw [resume,e,after_after,Nat.zero_add]

theorem Installed.pin (a : l.Installed (v++u::w) x y q) (b : Bool) :
    run x (l.date v.length b) (l.site v.length b)=
      if b then total u (last v q) else half u (last v q) := by
  rw [Layout.pin]
  cases b
  · exact a.column.raised
  exact a.column.added

theorem Installed.changed (a : l.Installed (v++u::w) x y q) (b : Bool) :
    run (l.edit x v.length b) (l.delay b) (l.site v.length true)=
      (!(run x (l.date v.length true) (l.site v.length true))) := by
  have r : l.Ready u (l.stage x v.length) (l.tape w (Pent.supply (l.margin (v++u::w).length) y))
      (last v q) := a.start.split.head
  have h := (r.edited b).1
  obtain ⟨c,d,e,_⟩ := l.address v.length b
  rw [resume_eq,Five.Guarded.after,shift,Ruler.frame,
    show -1+ -↑(l.cut v.length b-l.date v.length b+l.width b:Nat)+l.delay b=
      l.site v.length true by unfold site;omega] at h
  rw [Layout.pin]
  exact h

theorem room (l : Layout) (i j : Nat) (b : Bool) :
    let n := i+(j+1)
    let d := l.margin n
    let t := l.period n-l.date i b
    l.date i b+t=l.period n ∧
    l.delay b+(78+(l.ticks*j+(455+Quad.time d)))=t ∧
    l.cut i b-l.date i b+l.width b+(114+(l.cells*j+(611+Quad.cells d)))=t := by
  dsimp only
  obtain ⟨a,_,_,r,s⟩ := l.address i b
  obtain ⟨p,z⟩ := l.schedule (i+(j+1))
  rw [Nat.mul_add,Nat.mul_succ] at p z
  rw [Nat.mul_succ] at r s
  omega

theorem Installed.returned (a : l.Installed (v++u::w) x y q) (b : Bool) :
    let z := run (l.edit x v.length b) (l.period (v++u::w).length-l.date v.length b)
    Down z y ∧ Mode z (exit (last (v++flip b u::w) q)) := by
  let d := l.margin (v++u::w).length
  let z := Recurrent.frame (l.resume (l.stage x v.length) b) 6
  have r : l.Ready u (l.stage x v.length) (l.tape w (Pent.supply d y)) (last v q) :=
    a.start.split.head
  have k : l.Live w z (Pent.supply d y) (SerialAdd.next (flip b u) (last v q)) := (r.edited b).2
  have e := Pent.send (q:=exit (last (v++flip b u::w) q)) (x:=l.advance w.length z)
    (d:=d) (y:=y) (by rw [exit,encode_decode,last_append,last];exact k.chain)
  have h := (l.room v.length w.length b).2
  dsimp only [z,d] at e
  rw [advance,resume_eq,Three.Cards.recurrent_after,after_after,after_after,after_after,
    show 13*6=78 by rfl,show 19*6=114 by rfl,List.length_append,List.length_cons,h.1,h.2,
    ←Three.Cards.run_after] at e
  rw [List.length_append,List.length_cons]
  exact e

end Layout
end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.SerialAdd
