import Rule30.TrackChimeFrostFlightStencilPhase

/-! One physical ray per command number. Its displacement,
phase and sampling rule have no dependence on the table or tape. -/
namespace Rule30.TrackChime.Frost.Flight.Stencil
open HiddenTile.Ivy.Fifo (Word)
open Online (At)
set_option Elab.async false
set_option maxHeartbeats 500000

def offset (i : Nat) := singleton.tap (3*i+1)
def trace (i t : Nat) := Ruler.frame spark t (offset i)
def delay (i : Nat) := 4*unitAt i+phase (trace i) (unitAt i)
def date (i n : Nat) := n+delay i
def site (i n : Nat) := offset i+↑(date i n)

theorem complement (i : Nat) : flips (trace i) (unitAt i) := by
  intro t
  have e := Short.odd singleton (3*i+1) 1 (by decide)
  rw [show singleton.P=1 from rfl,Nat.one_mul,Nat.mul_one,Nat.pow_succ] at e
  have b := Pulse.edge e t
  unfold trace Ruler.frame offset unitAt
  rw [Nat.mul_comm 2 (2^(3*i)),Nat.add_comm t,Int.natCast_add,←Int.add_assoc]
  exact b.trans (Bool.xor_true _)

theorem recurrent {p : Nat → Bool} {F : Nat} (h : flips p F) (t k : Nat) :
    p (t+4*F*k)=p t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,show t+4*F*k+4*F=t+4*F*k+2*F+2*F by omega,
      h,h,Bool.not_not,ih]

theorem timed (i : Nat) : 4*unitAt i≤delay i ∧ delay i<8*unitAt i := by
  have a := (picked (complement i)).1
  unfold delay;omega

theorem atDelay (i : Nat) :
    trace i (delay i)=false ∧ trace i (delay i+1)=false ∧
    changeAt (trace i) (delay i+unitAt i)=true := by
  have z := (picked (complement i)).2
  rw [chosen,Bool.and_eq_true,Bool.and_eq_true,Bool.not_eq_true',Bool.not_eq_true'] at z
  have h (t : Nat) : trace i (4*unitAt i+t)=trace i t := by
    rw [show 4*unitAt i+t=t+4*unitAt i*1 by omega,recurrent (complement i)]
  rw [delay,h,Nat.add_assoc,h,changeAt,Nat.add_assoc,h,Nat.add_assoc,h]
  exact ⟨z.1.1,z.1.2,z.2⟩

theorem scale (i : Nat) :
    15-4*(unitAt i:Int)≤offset i ∧ offset i<15 := by
  have a := (Odometer.first_spec (singleton.delta (3*i+1)) (singleton.B (3*i+1))).1
  change singleton.distance (3*i+1)≤2*2^(3*i+1) at a
  rw [Nat.pow_succ] at a
  have b := positive (3*i+1)
  unfold offset unitAt
  change 15-4*((2^(3*i):Nat):Int)≤15-↑(singleton.distance (3*i+1)) ∧
    (15:Int)-↑(singleton.distance (3*i+1))<15
  omega

end Rule30.TrackChime.Frost.Flight.Stencil
