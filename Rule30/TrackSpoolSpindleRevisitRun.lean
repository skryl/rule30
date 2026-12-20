import Rule30.TrackSpoolSpindleRevisitCheck

/-!
An unbounded conditional rewrite of the same X byte, followed by a
literal reread. Both the control and the old letter are independent
initial data. Every other cell in the 23-site block is restored on
each turn. The observation sites are fixed in the moving frame.
-/
namespace Rule30.TrackSpool.Spindle.Revisit
open HiddenTile (Strip)
open Ruler (frame)
set_option maxRecDepth 5000
set_option maxHeartbeats 4500000

def initial (a c : Bool) : Row := fun i =>
  if i<0 then false else if i<23 then (seed a c).testBit i.toNat else east 0 i
def Live (x : Row) (j : Int) (a c : Bool) := Clock x j ∧ Strip x j 23 (seed a c)
def current (a c : Bool) : Nat → Bool
  | 0 => a
  | k+1 => update (current a c k) c
def time (k : Nat) := 1536*k

def Reading (x : Row) (j : Int) (a c : Bool) :=
  paper x j 8=input a ∧
  frame x 1 (j+21)=(!c) ∧
  paper (frame x 1132) (j+8) 8=input c ∧
  frame x 1534 (j+7)=update a c ∧
  paper (frame x 1536) j 8=input (update a c)

variable {x : Row} {j : Int} {a c : Bool}

theorem start (a c : Bool) : Live (initial a c) 0 a c := by
  constructor
  · apply active
    intro r l
    rw [initial,if_neg (by omega),if_neg (by omega)]
  intro i l
  rw [initial,if_neg (by omega),if_pos (by omega),show ((0:Int)+↑i).toNat=i by omega]

theorem independent (a b c d : Bool) (i : Int) (h : i≠6) (g : i≠7) (u : i≠21) :
    initial a c i=initial b d i := by
  rw [initial,initial]
  split
  · rfl
  split
  · exact (by decide : ∀a b c d : Bool,∀i : Fin 23,i.val≠6 → i.val≠7 → i.val≠21 →
      (seed a c).testBit i.val=(seed b d).testBit i.val) a b c d ⟨i.toNat,by omega⟩
      (by dsimp;omega) (by dsimp;omega) (by dsimp;omega)
  rfl

theorem Live.page (h : Live x j a c) : X x j a :=
  h.2.trim (by decide) (casesAll a c).2.1

theorem Live.layer (h : Live x j a c) (r : Nat) :
    Strip (frame x r) j 23 (word a c r) :=
  h.1.run h.2 (casesAll a c).1 r

theorem Live.next (h : Live x j a c) : Live (frame x 1536) j (update a c) c := by
  refine ⟨h.1.later (by decide),?_⟩
  rw [←(casesAll a c).2.2.2.2.2.2]
  exact h.layer _

theorem Live.turn (h : Live x j a c) (k : Nat) :
    Live (frame x (time k)) j (current a c k) c := by
  induction k with
  | zero => rw [time,Nat.mul_zero,Ruler.origin,current];exact h
  | succ k ih =>
    rw [time,Nat.mul_succ,Ruler.add,current]
    exact ih.next

theorem Live.control (h : Live x j a c) : X (frame x 1132) (j+8) c := by
  have z := (casesAll a c).2.2.2.2.1
  intro i l
  rw [show j+8+↑i=j+↑(8+i:Nat) by omega,h.layer 1132 _ (by omega),←z,
    show 256=2^8 by rfl,Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and,
    Nat.testBit_shiftRight]

theorem Live.shows (h : Live x j a c) : Reading x j a c :=
  ⟨h.page.literal,(h.layer 1 21 (by decide)).trans (casesAll a c).2.2.2.1,
    h.control.literal,(h.layer 1534 7 (by decide)).trans (casesAll a c).2.2.2.2.2.1,
    h.next.page.literal⟩

theorem forever (a c : Bool) (k : Nat) :
    Reading (frame (initial a c) (time k)) 0 (current a c k) c :=
  ((start a c).turn k).shows

end Rule30.TrackSpool.Spindle.Revisit
