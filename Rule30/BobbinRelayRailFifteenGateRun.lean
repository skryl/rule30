import Rule30.BobbinRelayRailFifteenGate00
import Rule30.BobbinRelayRailFifteenGate01
import Rule30.BobbinRelayRailFifteenGate10
import Rule30.BobbinRelayRailFifteenGate11

/-!
The same 504-ray plate adds three pulses, plus a fourth if either
control is set. After 45 scans this is OR accumulated into an
unbounded register. No bound or positivity premise is needed.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Accumulate
open RingScan Carry Shadow.Control Counter
set_option Elab.async false
set_option maxHeartbeats 2000000

variable {x : Tape} {i j n : Nat} {a b : Bool}

def gain (a b : Bool) := 3+(a || b).toNat

theorem base (h : Has x n 0) (v : Window x n 504 (panel a b)) :
    Has x (n+504) (gain a b) := by
  cases a <;> cases b
  · exact provenFor lastFive_ok (s:=path00) (w:=bits false false) h v checked00
  · exact provenFor lastFive_ok (s:=path01) (w:=bits false true) h v checked01
  · exact provenFor lastFive_ok (s:=path10) (w:=bits true false) h v checked10
  · exact provenFor lastFive_ok (s:=path11) (w:=bits true true) h v checked11

theorem addGate (h : Has x n i) (v : Window x n 504 (panel a b)) :
    Has x (n+504) (i+gain a b) := by
  induction i generalizing x with
  | zero => rw [Nat.zero_add];exact base h v
  | succ i ih =>
    obtain ⟨p,t⟩ := h.cons
    have e : At x (n+504) pulse15 := (v.sweep p).trans (restore a b).1
    rw [Nat.succ_add]
    exact e.extend (b:=train (i+gain a b)) (ih t (v.cycle p (restore a b).2))

theorem preserve (h : Has x n i) (v : Window x n 504 (panel a b)) (l : j≤i) :
    Window (passes x (15*j)) n 504 (panel a b) := by
  induction j generalizing x i with
  | zero => exact v
  | succ j ih =>
    cases i with
    | zero => omega
    | succ i =>
      rw [show 15*(j+1)=15+15*j by omega,passes_add]
      exact ih h.cons.2 (v.cycle h.cons.1 (restore a b).2) (by omega)

theorem disjunction (h : Has x n i) (v : Window x n 504 (panel a b)) :
    Has (passes x 45) (n+504) (i+(a || b).toNat) := by
  have q := (addGate h v).drop (j:=3) (by unfold gain;omega)
  rwa [show i+gain a b-3=i+(a || b).toNat by unfold gain;omega] at q

theorem conjunction (h : Has x n i) (v : Window x n 504 (panel (!a) (!b)))
    (l : (a && b).toNat≤i) :
    Has (passes x 60) (n+504) (i-(a && b).toNat) := by
  have e : gain (!a) (!b)+(a && b).toNat=4 := by cases a <;> cases b <;> decide
  have q := (addGate h v).drop (j:=4) (by omega)
  rwa [show i+gain (!a) (!b)-4=i-(a && b).toNat by omega] at q

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Accumulate
