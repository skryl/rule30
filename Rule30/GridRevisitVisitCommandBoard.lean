import Rule30.GridRevisitVisitCommandRun

/-!
One unedited orbit with three disjoint fields. The first count i is
written as i copies of the same pulse generator. The second count a
is loaded with a fixed phase bias of two. Neither input encoding
uses the opcode, a four-bit truth table indexed by the low pair of
digits. Changing that table changes only the middle 252 cells.
-/
namespace Rule30.Grid.Revisit.Visit.Command
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
set_option maxHeartbeats 22000000
set_option maxRecDepth 13000
set_option Elab.async false
set_option exponentiation.threshold 2048

variable {x y : Tape} {n i j a r : Nat} {q : Phase4} {b : Bool}
variable {u : Opcode}

def board (i a : Nat) (u : Opcode) : Tape :=
  Rec.concat (Field.head true).testBit 16
    (records i (prefixTape (plate u) (side 0 false (a+2))))

def atRay (i : Nat) := Saturate.cut i+252
def site (i : Nat) : Int := -76-8*↑i

theorem loaded (i a : Nat) (u : Opcode) :
    Running (board i a u) (Saturate.cut i) i true ∧
    drop (board i a u) (Saturate.cut i)=prefixTape (plate u) (side 0 false (a+2)) := by
  have t : Window (board i a u) 0 (14+2) (Field.head true).testBit := by
    intro k l
    rw [Nat.zero_add]
    exact if_pos l
  have h : Running (board i a u) 16 0 true :=
    ⟨rfl,⟨Live.fits_ok t (by decide +kernel)⟩⟩
  have r := preload i (s:=prefixTape (plate u) (side 0 false (a+2)))
    (by decide) h (Rec.tail _ _ _)
  rw [Nat.zero_add] at r
  exact r

theorem left (i a : Nat) (u : Opcode) :
    drop (board i a u) (atRay i)=side 0 false (a+2) := by
  have e := endStock (w:=plate u) (loaded i a u).2
  rwa [(widths u).1] at e

theorem finite (i a : Nat) (u : Opcode) :
    End (board i a u) (atRay i+(5+24*(a+2))) := by
  have e := Visit.edge 0 false (a+2)
  rw [←left i a u] at e
  refine ⟨e.1,?_⟩
  intro r l
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (by omega : atRay i≤r)
  exact e.2 s (by omega)

theorem physical (i a : Nat) (u : Opcode) :
    cells (board i a u) (finish i) (atRay i)=
      fillTrace (payload u).reverse (side 0 false (a+i+16)) := by
  obtain ⟨h,d⟩ := loaded i a u
  rw [cells_eq,atRay,output (by unfold Saturate.cut;omega) h d,
    show a+2+i+14=a+i+16 by omega]

theorem carried (i a : Nat) (u : Opcode) (k : Nat) :
    decode 0 false (payload u).reverse (cells (board i a u) (finish i) (atRay i)) k=
      (a+i+16)%2^k := by
  rw [physical]
  exact Visit.read _ _ _ _ _

theorem execute (i a : Nat) (u : Opcode) :
    Rule30.run (row (board i a u)) (197+12*i) (site i)=Logic.applyMask u.val (a+i) := by
  have p : ∀v : Opcode, ∀r : Fin 8,
      (Repeat.manyBits (payload v).reverse (Logic.chunk 0 false r)).testBit 5=
        Logic.applyMask v.val r := by decide +kernel
  have h := ((Logic.rotate 0 false (a+i+16)).feed (payload u).reverse) 5 (by decide)
  have d : Logic.applyMask u.val ((a+i)%8)=Logic.applyMask u.val (a+i) := by
    unfold Logic.applyMask Logic.high
    rw [Nat.mod_mod,show (a+i)%8%4=(a+i)%4 by omega]
  rw [←physical i a u,show (a+i+16)%8=(a+i)%8 by omega] at h
  have f := (h.trans (p u ⟨(a+i)%8,by omega⟩)).trans d
  rw [cells,show (↑(finish i):Int)-↑(atRay i+5:Nat)=site i by
    unfold finish site atRay Saturate.cut;omega] at f
  exact f

end Rule30.Grid.Revisit.Visit.Command
