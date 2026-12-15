import Rule30.CompassGrowthLoop
import Rule30.TwoMachine

/-!
A fixed five-instruction two-counter program. Each ordinary
transfer takes two distinct Rule 30 steps, one DECJZ and one INC.
A further INC X follows the final Y-zero test in every round.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter
open Two (Config Instr)

inductive PC where
  | testX | putY | testY | putX | grow
  deriving DecidableEq, Repr

def program : PC → Instr PC
  | .testX => .decX .putY .testY
  | .putY => .incY .testX
  | .testY => .decY .putX .grow
  | .putX => .incX .testY
  | .grow => .incX .testX

theorem running (s : Config PC) : ¬Two.stopped program s := by
  unfold Two.stopped
  cases s.pc <;> simp [program]

inductive Slot where
  | move (j : Nat) (out : Bool) (age : Nat)
  | grow (j : Nat)
  | boot (age : Nat)
  deriving DecidableEq, Repr

def Slot.j : Slot → Nat
  | .move j _ _ => j
  | .grow j => j
  | .boot _ => 0

def Slot.index : Slot → Nat
  | .move j _ _ => j
  | .grow j => j+1
  | .boot _ => 0

/-- Leave two units for each initial register unit. Every four
successive tap distances give at least two more units. -/
structure Track where
  d : Deck
  n : Nat
  room : 2*n≤d.cap 0

namespace Track
variable (q : Track)

def period (j : Nat) := q.d.period (4*j)
def ray (j : Nat) := q.d.tap (4*j)
def finish (j : Nat) := q.d.finish (4*j)
def start (j : Nat) := q.finish j-2*(q.n+j)
def entry (j : Nat) (o : Bool) := Slot.move j o (q.start j)

def age : Slot → Nat
  | .move _ _ s => s
  | .grow j => q.finish (j+1)
  | .boot s => s

def Valid : Slot → Prop
  | .move j _ s => q.start j≤s ∧ s≤q.finish j
  | .grow _ => True
  | .boot s => q.start 0≤s ∧ s<q.finish 0 ∧ (s-q.start 0)%2=0

def next : Slot → Slot
  | .move j o s =>
    if s=q.finish j then (if o then q.entry j false else .grow j)
    else .move j o (s+1)
  | .grow j => q.entry (j+1) true
  | .boot s => .move 0 true s

def report : Slot → Config PC
  | .move j o s =>
    let a := (q.finish j-s)/2
    let b := (s-q.start j)/2
    let mid := (s-q.start j)%2=1
    if o then ⟨if mid then .putY else .testX,a,b⟩
    else ⟨if mid then .putX else .testY,b,a⟩
  | .grow j => ⟨.grow,q.n+j,0⟩
  | .boot s => ⟨.grow,(q.finish 0-s)/2-1,(s-q.start 0)/2⟩

theorem stride (j : Nat) : q.period (j+1)=16*q.period j := by
  unfold period
  rw [Nat.mul_succ,q.d.double (4*j+3),q.d.double (4*j+2),q.d.double (4*j+1),q.d.double]
  omega

theorem slack (j : Nat) : q.finish j+2≤q.finish (j+1) := by
  let f := q.d.tape.e.distance
  let i := q.d.tape.i+4*j
  have a : f i<f (i+1) := q.d.tape.e.increasing (Nat.lt_succ_self _)
  have b : f (i+1)<f (i+2) := q.d.tape.e.increasing (Nat.lt_succ_self _)
  have c : f (i+2)<f (i+3) := q.d.tape.e.increasing (Nat.lt_succ_self _)
  have e : f (i+3)<f (i+4) := q.d.tape.e.increasing (Nat.lt_succ_self _)
  have u : 5≤f i := (q.d.tape.deeper (4*j)).room
  change (f i-3)/2+1+2≤(f (q.d.tape.i+4*(j+1))-3)/2+1
  rw [show q.d.tape.i+4*(j+1)=i+4 by unfold i;omega]
  omega

theorem width (j : Nat) : 2*(q.n+j)<q.finish j := by
  induction j with
  | zero =>
    have a : 2*q.n≤q.d.cap 0 := q.room
    exact Nat.lt_succ_of_le a
  | succ j ih => have := q.slack j;omega

theorem size (j : Nat) : q.finish j=q.start j+2*(q.n+j) := by
  have := q.width j
  unfold start
  omega

theorem bounds (j : Nat) :
    0<q.start j ∧ q.start j≤q.finish j ∧ q.finish j<q.period j := by
  have := q.width j
  exact ⟨Nat.sub_pos_of_lt this,Nat.sub_le _ _,(q.d.bounds _).2.2⟩

theorem first (j : Nat) (o : Bool) : q.Valid (q.entry j o) :=
  ⟨Nat.le_refl _,(q.bounds j).2.1⟩

theorem fresh {p : Slot} (h : q.Valid p) : q.Valid (q.next p) := by
  cases p with
  | grow j => exact q.first _ _
  | boot s => exact ⟨h.1,Nat.le_of_lt h.2.1⟩
  | move j o s =>
    rw [next]
    split
    · split
      · exact q.first _ _
      exact True.intro
    simp only [Valid] at h ⊢
    omega

theorem load (j : Nat) :
    q.report (q.entry j true)=⟨.testX,q.n+j,0⟩ ∧
    q.report (q.entry j false)=⟨.testY,0,q.n+j⟩ := by
  simp [entry,report,q.size,Nat.add_sub_cancel_left]

/-- Exactly one source instruction is executed, including the
temporary state after a successful decrement and before its INC. -/
theorem instruction {p : Slot} (h : q.Valid p) :
    q.report (q.next p)=Two.step program (q.report p) := by
  cases p with
  | boot s =>
    have a := q.size 0
    simp only [Valid] at h
    have b : (s-q.start 0)%2≠1 := by omega
    simp [next,report,b,Two.step,program]
    omega
  | grow j =>
    rw [next,(q.load _).1]
    rfl
  | move j o s =>
    rw [next]
    simp only [Valid] at h
    have a := q.size j
    split
    · rename_i e
      have m : s-q.start j=2*(q.n+j) := by omega
      cases o <;> simp [report,m,e,Two.step,program,q.size,entry,Nat.add_sub_cancel_left]
    by_cases mid : (s-q.start j)%2=1
    · have b : (s+1-q.start j)%2≠1 := by omega
      cases o <;> simp [report,mid,b,Two.step,program] <;> omega
    have b : (s+1-q.start j)%2=1 := by omega
    have c : (q.finish j-s)/2≠0 := by omega
    cases o <;> simp [report,mid,b,c,Two.step,program] <;> omega

end Track
end Rule30.Rotor.Front.Pair.Compass.Growth.Counter
