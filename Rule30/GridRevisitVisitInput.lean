import Rule30.GridRevisitVisitRead

/-!
A finite two-count input. Its eastern records and western odometer are installed independently. The unconditioned 204-tick approach adds a known 17 to the western phase. Each later visit transfers one unit from east to west.
-/
namespace Rule30.Grid.Revisit.Visit
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
open Arithmetic (Unitriangular Transform)
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

def input (i a : Nat) (q : Phase4) (b : Bool) :=
  Saturate.seed i (phase q a) b (drop (side q b a) 5)

def port (i : Nat) := Saturate.cut i+292
def time (j : Nat) := 204+12*j
def instant (i : Nat) := 216+12*i

def cells (x : Tape) (t n : Nat) : Tape := fun r =>
  Rule30.run (row x) t (↑t-↑(n+r : Nat))

variable {x : Tape} {n i j a : Nat} {q : Phase4} {b : Bool}

theorem cells_eq (x : Tape) (t n : Nat) : cells x t n=drop (steps x t) n := by
  funext i
  rw [←run_eq]
  simp only [cells,drop,atTime,Cascade.frame,Int.zero_add]

private theorem original (q : Phase4) (b : Bool) (a : Nat) :
    base (phase q a) b (drop (side q b a) 5)=side q b a := by
  funext r
  rw [Saturate.base,Rec.concat]
  by_cases h : r<5
  · exact (if_pos h).trans ((low q b a) _ h).symm
  rw [if_neg h,drop,show 5+(r-5)=r by omega]

theorem untouched (i a : Nat) (q : Phase4) (b : Bool) :
    drop (input i a q b) (port i)=side q b a :=
  (Saturate.raw i (phase q a) b _).trans (original q b a)

theorem finiteInput (i a : Nat) (q : Phase4) (b : Bool) :
    End (input i a q b) (port i+(5+24*a)) := by
  have e := edge q b a
  rw [←untouched i] at e
  refine ⟨e.1,?_⟩
  intro r l
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (by omega : port i≤r)
  exact e.2 s (by omega)

theorem loaded (i a : Nat) (q : Phase4) (b : Bool) :
    Running (input i a q b) (Saturate.cut i) i true ∧
    drop (input i a q b) (Saturate.cut i)=install (side q b (a+17)) := by
  rw [←add,Saturate.install,reserve,Repeat.unpacked]
  have t := arrival i (phase q a) b (drop (side q b a) 5)
  rw [original] at t
  exact t

theorem pair (i a : Nat) (q : Phase4) (b : Bool) (l : j≤i) :
    Both (steps (input i a q b) (time j)) (port i) (i-j) q b (a+17+j) :=
  both (by unfold Saturate.cut;omega) (loaded i a q b).1 (loaded i a q b).2 l

theorem readInput (i a : Nat) (q : Phase4) (b : Bool) (d : Nat) :
    decode q b [] (cells (input i a q b) 0 (port i)) d=a%2^d := by
  rw [cells_eq,steps,untouched]
  exact read q b [] a d

theorem readVisit (i a : Nat) (q : Phase4) (b : Bool) (l : j≤i) (d : Nat) :
    decode q b [] (cells (input i a q b) (time j) (port i)) d=(a+17+j)%2^d := by
  rw [cells_eq]
  exact (pair i a q b l).read d

theorem readOutput (i a : Nat) (q : Phase4) (b : Bool) (d : Nat) :
    decode q b closing (cells (input i a q b) (instant i) (port i)) d=(a+17+i)%2^d := by
  have g := pair i a q b (Nat.le_refl i)
  rw [Nat.sub_self] at g
  rw [cells_eq,show instant i=time i+12 by unfold time instant;omega,steps_add]
  exact g.after d

end Rule30.Grid.Revisit.Visit
