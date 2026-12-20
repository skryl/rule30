import Rule30.GridRevisitVisitWriteRun

/-!
A finite plate between two independent counts. The five address cells
agree at the input and output ages. The sixth cell is toggled according
to a four-bit truth table on the two low bits of the sum.
-/
namespace Rule30.Grid.Revisit.Visit.Write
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
open Command (Opcode)
variable {s : Tape} {u : Opcode} {k : Nat}

def attach (i : Nat) (u : Opcode) (s : Tape) : Tape :=
  Rec.concat (Field.head true).testBit 16 (records i (prefixTape (plate u) s))

def ray (i : Nat) := Saturate.cut i+428
def board (i a : Nat) (u : Opcode) := attach i u (side 0 false a)
def picture (i a : Nat) (u : Opcode) : Row :=
  fun j => row (board i a u) (j-↑(ray i-1:Nat))

theorem loaded (i : Nat) (u : Opcode) (s : Tape) :
    Running (attach i u s) (Saturate.cut i) i true ∧
    drop (attach i u s) (Saturate.cut i)=prefixTape (plate u) s := by
  have t : Window (attach i u s) 0 (14+2) (Field.head true).testBit := by
    intro k l
    rw [Nat.zero_add]
    exact if_pos l
  have h : Running (attach i u s) 16 0 true :=
    ⟨rfl,⟨Live.fits_ok t (by decide +kernel)⟩⟩
  have r := preload i (s:=prefixTape (plate u) s) (by decide) h (Rec.tail _ _ _)
  rw [Nat.zero_add] at r
  exact r

theorem original (i a : Nat) (u : Opcode) :
    drop (board i a u) (ray i)=side 0 false a := by
  have e := endStock (w:=plate u) (loaded i u (side 0 false a)).2
  rwa [(constants u).1] at e

theorem finite (i a : Nat) (u : Opcode) :
    End (board i a u) (ray i+(5+24*a)) := by
  have e := Visit.edge 0 false a
  rw [←original i a u] at e
  refine ⟨e.1,?_⟩
  intro r l
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (by omega : ray i≤r)
  exact e.2 s (by omega)

def raw (x : Row) (t r : Nat) := Rule30.run x t (↑t-1-↑r)

theorem translate (i a : Nat) (u : Opcode) (t r : Nat) :
    raw (picture i a u) t r=steps (board i a u) t (ray i+r) := by
  have z (j : Int) : Rule30.run (picture i a u) t j=
      Rule30.run (row (board i a u)) t (j-↑(ray i-1:Nat)) := by
    induction t generalizing j with
    | zero => rfl
    | succ t ih =>
      rw [Rule30.run,Rule30.run,Rule30.step,Rule30.step,ih,ih,ih,
        show j-1-↑(ray i-1:Nat)=j-↑(ray i-1:Nat)-1 by omega,
        show j+1-↑(ray i-1:Nat)=j-↑(ray i-1:Nat)+1 by omega]
  rw [raw,z,←run_eq]
  simp only [atTime,Cascade.frame,Int.zero_add]
  rw [show (↑t:Int)-1-↑r-↑(ray i-1:Nat)=↑t-↑(ray i+r:Nat) by unfold ray;omega]

theorem execute (i a : Nat) (u : Opcode) :
    let x := picture i a u
    (∀r<5,raw x (finish i) r=raw x (start i) r) ∧
    raw x (finish i) 5=(raw x (start i) 5 ^^ u.val.testBit ((a+i)%4)) := by
  obtain ⟨h,d⟩ := loaded i u (side 0 false a)
  have f := operation (by unfold Saturate.cut;omega) h d (Visit.low _ _ _)
  simp only [translate]
  exact f

theorem full (i a : Nat) (u : Opcode) (k : Nat) :
    decode 0 false (payload u).reverse (raw (picture i a u) (finish i)) k=
      (a+i+count u)%2^k := by
  obtain ⟨h,d⟩ := loaded i u (side 0 false a)
  have e := (views (by unfold Saturate.cut;omega) h d).2
  have f : raw (picture i a u) (finish i)=drop (steps (board i a u) (finish i)) (ray i) :=
    funext fun r => translate _ _ _ _ r
  rw [f,board,ray,e,applyTo,Visit.add,Visit.add]
  exact Visit.read _ _ _ _ _

end Rule30.Grid.Revisit.Visit.Write
