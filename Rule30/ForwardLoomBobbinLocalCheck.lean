import Rule30.ForwardLoomBobbinLocal
import Rule30.ForwardLoomBobbinNeutralRotor

/-! A cut is stationary when its prefix has the same length after
one carrier period. Check each such cut on the two clocks. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Gear.Local
open Action (act below rep)
open Counter.Exit (trace trace_eq)
set_option Elab.async false

def down : Tape → Tape → Tape
  | [],w => w
  | p::s,w => down s (Exact.sendFast p w).ones

theorem down_eq (s w : Tape) : down s w=below w s := by
  induction s generalizing w with
  | nil => rfl
  | cons p s ih => rw [down,Exact.sendFast.eq,ih,below]

def mark (s : Tape) (a b : Nat) := a != b || test s

def check (s : Tape) (a b : Nat) : Tape → Bool
  | [] => mark s a b
  | r::w => mark s a b &&
    check (trace s [r]) (a+1) (b+(down s [r]).length) w

theorem checked {x y s : Tape} {a b : Nat} (e : check s a b (x++y)=true)
    (l : a+x.length=b+(below x s).length) : test (act x s)=true := by
  induction x generalizing s a b with
  | nil =>
    have z : below [] s=[] := by
      clear e l
      induction s with
      | nil => rfl
      | cons p s ih => exact ih
    rw [z,List.length_nil,Nat.add_zero,Nat.add_zero] at l
    have m : mark s a b=true := by
      cases y with
      | nil => exact e
      | cons r y => exact (Bool.and_eq_true_iff.mp e).1
    rw [Action.none]
    simpa [mark,l] using m
  | cons r x ih =>
    rw [List.cons_append,check,Bool.and_eq_true,trace_eq,down_eq] at e
    rw [show r::x=[r]++x from rfl,Action.append]
    apply ih e.2
    rw [show r::x=[r]++x from rfl,Action.below.product,List.length_append,
      List.length_append,show [r].length=1 from rfl] at l
    omega

def rotorPhases : Tape := [3,1,4,4,2,1,1]

set_option maxRecDepth 36000
set_option maxHeartbeats 24000000

theorem rotorCheck :
    check rotorPhases 0 0 Rotor.cut.ones=true ∧
    trace rotorPhases Rotor.cut.ones=[1,4,4,2,1,1,3] ∧
    down rotorPhases Rotor.cut.ones=Rotor.cut.ones := by
  decide +kernel

theorem gearCheck (i : Index) : check (Neutral.route i 4) 0 0 (row i)=true := by
  have f : ∀j : Index,j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by decide
  rcases f i with rfl|rfl|rfl|rfl <;> decide +kernel

end Rule30.ForwardLoom.Bobbin.Fifo.Gear.Local
