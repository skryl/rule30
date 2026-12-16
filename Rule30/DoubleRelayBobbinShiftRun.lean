import Rule30.DoubleRelayBobbinShift

/-! Literal command dates for the repeated register transfer and
the marker decision. At every marker one high writes the entire
chosen record. There is no prescribed sequence of phase choices. -/
namespace Rule30.DoubleRelay.Bobbin.Shift
open ForwardLoom.Bobbin (copies)
open HiddenTile.Ivy.Fifo (Word)
open Code (cycle plus passBy)
set_option Elab.async false

def state (c : Control) (s : State) : Nat → State
  | 0 => s
  | k+1 => turn c (state c s k)

def clock (c : Control) (s : State) := Code.elapsed (start c s)
def headTime (s : State) := 4*prefixCount s
def offset (pc : Bool) : Nat := if pc then 3 else 1
def visit (c : Control) (s : State) (k : Nat) :=
  clock c s k+headTime (state c s k)

def pending (c : Control) (s : State) :=
  atPhase c (low s.x) (rest s++copies X (made c s.x))

def Writes (c : Control) (v : CTS.Config (program c)) (t : Nat) (out : Word) :=
  ∃tail,(iterateSource CTS.next v t).tape=true::tail ∧
    (iterateSource CTS.next v (t+1)).tape=tail++out

theorem transfer (c : Control) (s : State) (k : Nat) :
    Code.epoch (start c s) k=start c (state c s k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Code.epoch,ih,step,state]

theorem reached (c : Control) (s : State) (k : Nat) :
    iterateSource CTS.next (start c s) (clock c s k)=start c (state c s k) :=
  (Code.source _ _).trans (transfer _ _ _)

theorem advance (c : Control) (s : State) (k : Nat) :
    clock c s (k+1)=visit c s k+(8+8*(state c s k).y) := by
  rw [clock,Code.elapsed,transfer]
  change Code.elapsed _ k+(word _).length=_
  rw [ticks,←Nat.add_assoc];rfl

theorem unbounded (c : Control) (s : State) (k : Nat) : 8*k≤clock c s k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [advance,visit]
    omega

theorem live (c : Control) (s : State) : ¬Halts CTS.next CTS.halted (start c s) := by
  rw [Code.boundary]
  rintro ⟨k,h⟩
  rw [transfer] at h
  have a := ticks (state c s k)
  change word (state c s k)=[] at h
  rw [h,List.length_nil] at a
  omega

theorem ready (c : Control) (s : State) :
    iterateSource CTS.next (start c s) (headTime s)=pending c s := by
  have a := passBy (p:=program c) (slot s.pad) (copies X (prefixCount s)) (rest s)
  rw [copies.length,show X.length=4 by rfl,prefixCount,head,←send,onX] at a
  exact a

theorem gate (c : Control) (s : State) (k : Nat) :
    iterateSource CTS.next (start c s) (visit c s k)=pending c (state c s k) := by
  rw [visit,plus,reached,ready]

private theorem markerWrite (c : Control) (p pc : Bool) (v : Word) :
    Writes c (atPhase c p (marker pc++v)) (offset pc) (record c pc p) := by
  cases pc
  · refine ⟨[false,false,false,false,false,false]++v,?_,?_⟩ <;> cases p <;> rfl
  refine ⟨[false,false,false,false]++v,?_,?_⟩ <;> cases p <;> rfl

theorem selected (c : Control) (s : State) (k : Nat) :
    let a := state c s k
    Writes c (start c s) (visit c s k+offset a.pc) (record c a.pc (low a.x)) := by
  dsimp only
  rw [Writes,Nat.add_assoc,plus,plus _ (visit c s k) (_+1),gate,pending,rest,List.append_assoc]
  exact markerWrite _ _ _ _

theorem shiftState (c : Control) (s : State) (k n : Nat) :
    state c s (k+n)=state c (state c s k) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ,state,ih,state]

end Rule30.DoubleRelay.Bobbin.Shift
