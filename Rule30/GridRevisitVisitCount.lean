import Rule30.Odometer
import Rule30.BobbinRelayRailTwentyThreeParallelFieldSaturateBoot

/-!
Two live values share the twelve-tick boundary. The eastern count is decremented. An independent western phase advances by one with every visit. The phase has no fixed upper bound and starts from a finite word.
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

def seed (q : Phase4) (b : Bool) : Tape :=
  Rec.concat (coded q b).testBit 5 (fun i => i==0)

def side (q : Phase4) (b : Bool) (a : Nat) := fillTrace (stack a) (seed q b)

variable {x : Tape} {n i j a : Nat} {q : Phase4} {b c : Bool}

theorem low (q : Phase4) (b : Bool) (a : Nat) :
    Stores (side q b a) (phase q a) b :=
  Stores.turns (s:=seed q b) (fun _ l => if_pos l) a

theorem add (q : Phase4) (b : Bool) (a j : Nat) :
    fillTrace (stack j) (side q b a)=side q b (a+j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [show stack (j+1)=history++stack j from rfl,fill_append,ih]
    rw [side,side,Nat.add_succ,show stack (a+j+1)=history++stack (a+j) from rfl,fill_append]

def Both (x : Tape) (n i : Nat) (q : Phase4) (b : Bool) (a : Nat) :=
  Level x n i ∧ drop x n=side q b a

theorem Both.visit (h : Both x n i q b a) (l : j≤i) :
    Both (steps x (12*j)) n (i-j) q b (a+j) := by
  obtain ⟨p,d⟩ := h
  obtain ⟨r,_,e⟩ := p.visit (by rw [d];exact (low _ _ _).opened) l
  exact ⟨r,by rw [e,d,add]⟩

theorem arrive (hn : 2≤n) (h : Running x n i c)
    (d : drop x n=install (side q b a)) :
    Both (steps x 204) (n+292) i q b a :=
  subtract hn h d (low q b a).opened

theorem both (hn : 2≤n) (h : Running x n i c)
    (d : drop x n=install (side q b a)) (l : j≤i) :
    Both (steps x (204+12*j)) (n+292) (i-j) q b (a+j) := by
  rw [steps_add]
  exact (arrive hn h d).visit l

theorem Both.low (h : Both x n i q b a) :
    Stores (drop x n) (phase q a) b := by rw [h.2];exact Visit.low q b a

theorem Both.exit (h : Both x n 0 q b a) :
    Saturate.Word (drop (steps x 12) n) (released (phase q a) b) :=
  h.1.exit h.low

end Rule30.Grid.Revisit.Visit
