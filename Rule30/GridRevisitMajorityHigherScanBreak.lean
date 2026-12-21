import Rule30.GridRevisitMajorityHigherScanBoard
import Rule30.GridRevisitMajorityHigherScanClock

/-!
Actual nearest-neighbor Rule 30 samples suffice to witness the clock failure. Once the moving pair is located, the test of one transition has no global phase or count parameter.
-/
namespace Rule30.Grid.Revisit.Majority
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field
open Twin.Stage
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000
set_option Elab.async false

namespace Higher.Lever.Sweep.Patch

variable {w : List Nat} {l i k m j t : Nat} {a : Tape}

def place (w : List Nat) (a : Tape) : Int := ↑(arrival w a)-↑(port 0 w)-10
def read (y : Row) (p : Int) : Diagonal.Digit := (y p,y (p+1))
def Break (y : Row) (p : Int) := read (Rule30.run y 1) (p-1)≠beat (read y p)
def fires (w : List Nat) (l : Nat) (a : Tape) (t : Nat) :=
  Break (Rule30.run (board w l a) (arrival w a+t)) (place w a-↑t)

theorem atSite (w : List Nat) (a : Tape) (h : 2*t≤l+3) :
    read (Rule30.run (board w l a) (arrival w a+t)) (place w a-↑t)=
      oscillator (arm w a) (port 0 w) (value w a) t := by
  rw [read,board,oscillator,
    show place w a-↑t=↑(arrival w a+t:Nat)-↑(port 0 w+10+2*t:Nat) by unfold place;omega,
    show ↑(arrival w a+t:Nat)-↑(port 0 w+10+2*t:Nat)+(1:Int)=
      ↑(arrival w a+t:Nat)-↑(port 0 w+9+2*t:Nat) by omega,
    Selector.Weighted.tap _ _ _ _ _ (by unfold radius port;omega),
    Selector.Weighted.tap _ _ _ _ _ (by unfold radius port;omega),arm,reference,←steps_add,
    arrival,Nat.add_assoc]

theorem localTest (w : List Nat) (a : Tape) (h : 2*t≤l+1) :
    fires w l a t ↔ Alarm (arm w a) (port 0 w) (value w a) t := by
  rw [fires,Break,←run_add,Nat.add_assoc,
    show place w a-↑t-1=place w a-↑(t+1:Nat) by omega,
    atSite _ _ (by omega),atSite _ _ (by omega)]
  rfl

theorem continuous (w : List Nat) (a : Tape) (b : a 0=false) (h : value w a=0)
    (e : 2*(t+1)≤l+1) :
    ¬fires w l a (t+1) ∧
    read (Rule30.run (board w l a) (arrival w a+(t+2))) (place w a-↑(t+2:Nat))=
      (false,odd t) := by
  have r := ready w a
  rw [b] at r
  have g := (silent r).mpr h
  rw [localTest _ _ e,atSite _ _ (by omega)]
  exact ⟨g t,rhythm r (fun j _ => g j)⟩

theorem interrupt (w : List Nat) (a : Tape) (b : a 0=false)
    (h : value w a=power k (2*m+1)) (e : index k<l) :
    (∀t<index k/2,¬fires w l a (t+1)) ∧ fires w l a (index k/2+1) := by
  have r := ready w a
  rw [b,h] at r
  obtain ⟨g,p⟩ := fire r
  refine ⟨fun t ht => ?_,?_⟩
  · rw [localTest _ _ (by omega),h]
    exact g t ht
  rw [localTest _ _ (by omega),h]
  exact p

theorem available (w : List Nat) (a : Tape) (b : a 0=false) :
    (∃t<48*w.sum,fires w (96*w.sum) a (t+1)) ↔ 0<value w a := by
  constructor
  · rintro ⟨t,g,p⟩
    by_cases e : value w a=0
    · exact False.elim ((continuous w a b e (by omega : 2*(t+1)≤96*w.sum+1)).1 p)
    omega
  intro p
  obtain ⟨k,m,h⟩ := split _ p
  have z := limit w a h
  exact ⟨index k/2,by omega,(interrupt w a b h z).2⟩

end Higher.Lever.Sweep.Patch

end Rule30.Grid.Revisit.Majority
