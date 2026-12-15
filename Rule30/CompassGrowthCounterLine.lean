import Rule30.CompassGrowthCounterWaveSeed

/-!
An unbounded serial control bus along the leftmost characteristic.
Each tick implements an arbitrary Boolean transition on its incoming
physical state. The complete lower continuation is independent of
that state and of every site above it.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line
open Stop.Wave (back pad)
open Queue.Flare (terminal)

structure Pins where
  low : Bool
  high : Bool
  deriving DecidableEq

def Pins.apply (p : Pins) (b : Bool) := localRule p.low p.high b

def driver (f : Bool → Bool) : Pins := ⟨!(f true),f false ^^ !(f true)⟩

theorem driven (f : Bool → Bool) (b : Bool) : (driver f).apply b=f b := by
  cases b <;> simp only [Pins.apply,driver,localRule] <;>
    cases f true <;> cases f false <;> rfl

def point (n : Nat) (ps : List Pins) := terminal n+↑ps.length

def tail : List Pins → Nat → Bool
  | [] => pad
  | p::ps =>
    fun i => match i with
      | 0 => false
      | 1 => p.high
      | j+2 => back p.low p.high (tail ps) j

def Ready (z : Row) (n : Nat) (ps : List Pins) :=
  ∀ i : Nat, 0<i → z (point n ps-↑i)=tail ps i

def value (z : Row) (n : Nat) (ps : List Pins) := z (point n ps)

theorem shift (n : Nat) (p : Pins) (ps : List Pins) :
    point n (p::ps)=point n ps+1 := by simp [point,Int.add_assoc]

variable {n : Nat} {z : Row} {p : Pins} {ps : List Pins}

theorem Ready.pins (h : Ready z n (p::ps)) :
    z (point n ps-1)=p.low ∧ z (point n ps)=p.high := by
  have l := h 2 (by decide)
  have r := h 1 (by decide)
  rw [shift,show point n ps+1-↑(2:Nat)=point n ps-1 by omega] at l
  rw [shift,show point n ps+1-↑(1:Nat)=point n ps by omega] at r
  exact ⟨l,r⟩

theorem Ready.written (h : Ready z n (p::ps)) :
    value (run z 1) n ps=p.apply (value z n (p::ps)) := by
  obtain ⟨l,r⟩ := h.pins
  change localRule (z (point n ps-1)) (z (point n ps)) (z (point n ps+1))=_
  rw [l,r,value,shift];rfl

theorem Ready.next (h : Ready z n (p::ps)) : Ready (run z 1) n ps := by
  obtain ⟨l,r⟩ := h.pins
  have a (j : Nat) :
      z (point n ps-1-↑j)=back p.low p.high (tail ps) j := by
    have g := h (j+2) (by omega)
    rw [shift,show point n ps+1-↑(j+2:Nat)=point n ps-1-↑j by omega] at g
    exact g
  intro i hi
  rw [run,run,step,localRule]
  cases i with
  | zero => omega
  | succ i =>
    rw [show point n ps-↑(i+1:Nat)-1=point n ps-1-↑(i+1:Nat) by omega,
      show point n ps-↑(i+1:Nat)=point n ps-1-↑i by omega,a,a]
    cases i with
    | zero =>
      rw [show point n ps-1-↑(0:Nat)+1=point n ps by omega,r,back,back]
      simp
    | succ i =>
      rw [show point n ps-1-↑(i+1:Nat)+1=point n ps-1-↑i by omega,a,back]
      simp

theorem Ready.same (h : Ready z n ps) {u : Row} (a : ∀ i<point n ps,u i=z i) :
    Ready u n ps := by
  intro j hj
  rw [a _ (by omega),h _ hj]

theorem Ready.replace (h : Ready z n ps) (b : Bool) :
    Ready (Growth.replace z (point n ps) b) n ps := by
  apply h.same
  intro i hi
  rw [Growth.replace,if_neg (by omega)]

def eval : List Pins → Bool → Bool
  | [],b => b
  | p::ps,b => eval ps (p.apply b)

theorem Ready.flow (h : Ready z n ps) :
    Ready (run z ps.length) n [] ∧
      run z ps.length (terminal n)=eval ps (value z n ps) := by
  induction ps generalizing z with
  | nil => exact ⟨h,by simp [eval,value,point,run]⟩
  | cons p ps ih =>
    rw [List.length_cons,Nat.add_comm,run_add,eval,←h.written]
    exact ih h.next

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line
