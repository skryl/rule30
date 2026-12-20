import Rule30.GridRevisitVisitDuetRun

/-!
A common 696-site instruction field and two unbounded input fields
on blank tails. The same six moving cells are sampled three times.
All cells west of the instruction after the first write are independent
of the second instruction.
-/
namespace Rule30.Grid.Revisit.Visit.Duet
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
variable {s : Tape} {u : Program} {k : Nat}

def attach (i : Nat) (u : Program) (s : Tape) : Tape :=
  Rec.concat (Field.head true).testBit 16 (records i (prefixTape (plate u) s))

def ray (i : Nat) := Saturate.cut i+696
def board (i a : Nat) (u : Program) := attach i u (side 0 true a)
def picture (i a : Nat) (u : Program) : Row :=
  fun j => row (board i a u) (j-↑(ray i-1:Nat))

theorem loaded (i : Nat) (u : Program) (s : Tape) :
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

theorem original (i a : Nat) (u : Program) :
    drop (board i a u) (ray i)=side 0 true a := by
  have e := endStock (w:=plate u) (loaded i u (side 0 true a)).2
  rwa [(constants u).1] at e

theorem finite (i a : Nat) (u : Program) :
    End (board i a u) (ray i+(5+24*a)) := by
  have e := Visit.edge 0 true a
  rw [←original i a u] at e
  refine ⟨e.1,?_⟩
  intro r l
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (by omega : ray i≤r)
  exact e.2 s (by omega)

def raw (x : Row) (t r : Nat) := Rule30.run x t (↑t-1-↑r)

theorem translate (i a : Nat) (u : Program) (t r : Nat) :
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


theorem observe (i a t : Nat) (u : Program) :
    raw (picture i a u) t=see (board i a u) (Saturate.cut i) t :=
  funext fun r => translate _ _ _ _ r

theorem execute (i a : Nat) (b : Bool) (v : Selector) :
    let x := picture i a (choose b v)
    Effect (raw x (start i)) (raw x (middle i)) (a+i) (first b) ∧
    Effect (raw x (middle i)) (raw x (finish i)) (a+i) (second v) := by
  obtain ⟨h,d⟩ := loaded i (choose b v) (side 0 true a)
  simp only [observe]
  exact program (by unfold Saturate.cut;omega) h d (Visit.low _ _ _)

theorem midway (i a : Nat) (b : Bool) (v : Selector) :
    raw (picture i a (choose b v)) (middle i)=opening b (side 0 true (a+i)) := by
  obtain ⟨h,d⟩ := loaded i (choose b v) (side 0 true a)
  have f := (views (by unfold Saturate.cut;omega) h d).2.1
  rw [(choices b v).1,Visit.add] at f
  rw [observe]
  exact f

theorem independent (i a : Nat) (b : Bool) (v w : Selector) :
    raw (picture i a (choose b v)) (middle i)=
      raw (picture i a (choose b w)) (middle i) := by
  rw [midway,midway]

end Rule30.Grid.Revisit.Visit.Duet
