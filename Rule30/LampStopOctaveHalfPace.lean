import Rule30.LampStopOctaveHalfTriadArithmetic
import Rule30.TrackSpoolQuotientDelayPaceSignal

/-!
The weighted bank can drive all three arithmetic ports without any
phase correction at read time. A fixed true slot contributes no delay.
Its weight depends only on the other weights, the number of slots and
optional blank slots. The clock intercept is a multiple of 272 ticks.
-/
namespace Rule30.LampStop.Octave.Half.Bank
open TrackSpool.Quotient.Delay (Code bound sum)
open HiddenFollow.Phase.Bridge (Arrival)
open Ruler (frame)
open Triad (digit low middle high pins majority)

def value (v : Code) := bound v-sum v
def fill (v : Code) (n : Nat) :=
  99*(2759+6467*(v.length+1+n)+4613*bound v)%272
def extend (v : Code) (n : Nat) :=
  v++(fill v n,true)::List.replicate n (0,false)
def bias (v : Code) (n : Nat) :=
  (2759+TrackSpool.Quotient.Delay.Pace.base (extend v n))/272
def count (v : Code) (n : Nat) := 8*bias v n+value v
def row (j : Int) (y : Row) (v : Code) (n : Nat) :=
  TrackSpool.Quotient.Delay.Pace.signal (Triad.board j y) j (extend v n)

open TrackSpool.Quotient TrackSpool.Quotient.Delay

theorem neutral (v : Code) (n : Nat) :
    value (extend v n)=value v ∧ bound (extend v n)=bound v+fill v n ∧
    (extend v n).length=v.length+1+n := by
  obtain ⟨_,_,_,a,b,_⟩ := Delay.add v ((fill v n,true)::List.replicate n (0,false))
  have g := Delay.blank n
  simp only [bound,sum,g.1,g.2,Nat.add_zero,if_true] at a b
  unfold value extend
  rw [a,b,List.length_append,List.length_cons,List.length_replicate]
  exact ⟨by omega,rfl,by omega⟩

theorem aligned (v : Code) (n : Nat) :
    Pace.padding (extend v n)=0 ∧ Pace.age (extend v n)=4*bias v n := by
  obtain ⟨_,a,b⟩ := neutral v n
  have g : 2759+Pace.base (extend v n)=272*bias v n := by
    rw [bias,Pace.base,a,b,fill]
    omega
  have p : Pace.padding (extend v n)=0 := by
    rw [Pace.padding,g]
    omega
  have t := (Pace.dimensions (extend v n)).1
  rw [Pace.pack,Pace.tail,p,List.replicate_zero,List.append_nil] at t
  exact ⟨p,by omega⟩

theorem source (j : Int) (y : Row) (v : Code) (n : Nat) :
    Arrival (row j y v n) j 30 .high (34*count v n) := by
  have h := Pace.arrives (Triad.board j y) j (extend v n)
  have g := (neutral v n).1
  unfold value at g
  rw [(aligned v n).2,g,show 2*(4*bias v n)+ (bound v-sum v)=count v n by
    unfold count value;omega] at h
  exact h

theorem phase (v : Code) (n : Nat) :
    digit (count v n)=digit (value v) ∧
    time (count v n)=272*bias v n+time (value v) ∧
    Triad.arrival (count v n)=272*bias v n+Triad.arrival (value v) := by
  have h : digit (count v n)=digit (value v) := by
    apply Fin.ext
    simp only [digit,count]
    omega
  refine ⟨h,by unfold time count;omega,?_⟩
  unfold Triad.arrival Triad.date
  rw [h]
  unfold count
  omega

theorem arithmetic (j : Int) (y : Row) (v : Code) (n : Nat) :
    let x := row j y v n
    let t := 272*bias v n+time (value v)+10
    let i := digit (value v)
    pins i (frame x t) (j-176) ∧
    frame x (t+3) (j-176)=(!(low i && middle i && high i)) ∧
    frame x (t+4) (j-174)=majority (low i) (middle i) (high i) ∧
    Triad.Signal x (j-176) (count v n) := by
  obtain ⟨a,b,_⟩ := phase v n
  obtain ⟨r,u⟩ := Triad.issue (Pace.left _ _ _) (source j y v n)
  rw [a,b] at u
  obtain ⟨d,e,_⟩ := Triad.compute u
  rw [←Ruler.add] at d e
  rw [show j-176+2=j-174 by omega] at e
  exact ⟨Triad.cells u,d,e,r⟩

theorem exterior (j : Int) (y : Row) (v : Code) (n : Nat) :
    (∀i,i<j-176 → row j y v n i=y i) ∧
    ∀i,Pace.top j (extend v n)+2521≤i → row j y v n i=false := by
  refine ⟨?_,Pace.right _ _ _⟩
  intro i l
  rw [row,Pace.left _ _ _ _ (by omega),Triad.board,Gate.board,west _ _ _ (by omega),
    Gate.ground,if_pos (by omega),Triad.ready,if_pos (by omega)]

end Rule30.LampStop.Octave.Half.Bank
