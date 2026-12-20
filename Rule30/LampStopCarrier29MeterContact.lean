import Rule30.LampStopCarrier29MeterBoard

/-! The complete count is transferred to an odometer on the same row at the first non-clock trit. -/
namespace Rule30.LampStop.Carrier29.Meter
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048
open Arithmetic

def Contact (x : Row) (n i k : Nat) :=
  Shows x n pulse ∧ Agree (tap i+1) (strip x n) (turn (29*k) seed)

variable {x : Row} {n p t i k a r : Nat} {b : Bool} {v : List Bool}

theorem step (h : trit x n t=clock (a+t)) :
    strip (frame x (t+1)) n=act (drive (a+t)) (strip (frame x t) n) := by
  have d : (drive (a+t)).1=frame x t (1-↑n) ∧
      ((drive (a+t)).1 || (drive (a+t)).2)=(frame x t (1-↑n) || frame x t (2-↑n)) := by
    rw [drive,←h,Quad.Pulse.Beat.Toggle.trit]
    cases frame x t (1-↑n) <;> cases frame x t (2-↑n) <;> exact ⟨rfl,rfl⟩
  funext i
  rw [strip,Three.drift,Arithmetic.act]
  congr 1
  match i with
  | 0 => rw [Arithmetic.drive,d.2];congr 2 <;>omega
  | 1 => rw [Arithmetic.drive,d.1,strip];congr 2 <;>omega
  | i+2 => rw [Arithmetic.drive,strip,strip];congr 2 <;>omega

theorem track (h : Arrival x n p t) (e : p%29=a%29)
    (s : Agree (tap i+1) (strip x n) (turn a seed)) (l : r≤t) :
    Agree (tap i+1) (strip (frame x r) n) (turn (a+r) seed) := by
  induction r with
  | zero => rwa [Ruler.origin,Nat.add_zero]
  | succ r ih =>
    have m := (h.prior r l).trans (clock_congr (u:=a+r) (by omega))
    rw [step m,←Nat.add_assoc]
    exact (Arithmetic.control _).preserve (ih (by omega))

theorem phase (i : Nat) (v : List Bool) :
    ∃q,2+date (pad i v)=29*(v.count true+2^(i+1)*q) := by
  obtain ⟨q,l⟩ := (lifted ((v.length+9)/29) i).2.2
  refine ⟨4*q,?_⟩
  have a : (pad i v).count true=v.count true := by simp [pad,List.count_replicate]
  rw [date,cost,length,a,slots,Nat.pow_succ,Nat.mul_assoc,←Nat.mul_assoc 2 4,
    Nat.mul_left_comm (2^i) (2*4) q]
  omega

theorem periodic (i k q : Nat) :
    Agree (tap i+1) (turn (29*(k+2^(i+1)*q)) seed) (turn (29*k) seed) := by
  induction q with
  | zero => simp [Agree]
  | succ q ih =>
    rw [Nat.mul_succ,←Nat.add_assoc]
    have b := meter.same honest (k+2^(i+1)*q) (i+1)
    rw [state,state] at b
    have l : tap i < meter.tap (i+1) := meter.grows i
    exact fun j m => (b _ (by omega)).trans (ih j m)

theorem at_time (h : Arrival x n p t) (e : p%29=a%29)
    (s : Agree (tap i+1) (strip x n) (turn a seed))
    (q : ∃q,a+t=29*(k+2^(i+1)*q)) : Contact (frame x t) n i k := by
  have g := track h e s (Nat.le_refl t)
  obtain ⟨q,y⟩ := q
  rw [y] at g
  exact ⟨h.active,fun j l => (g j l).trans (periodic i k q j l)⟩

theorem seen (v : List Bool) (i : Nat) (b : Bool) :
    Contact (frame (load v i b) (date (pad i v))) (port (pad i v)) i (v.count true) :=
  at_time (trigger v i b) (aligned i v) (installed v i b) (phase i v)

theorem Contact.all (h : Contact x n i k) (j : Nat) (l : j≤i) :
    strip x n (tap j)=meter.sample mask k j := by
  have a : tap j≤tap i := by
    rcases Nat.eq_or_lt_of_le l with e|lt
    · rw [e];exact Nat.le_refl _
    exact Nat.le_of_lt (meter.increasing lt)
  rw [h.2 _ (by omega),Odometer.Clock.sample,state]
  rfl

theorem Contact.decode (h : Contact x n i k) :
    meter.decode mask (strip x n) (i+1)=k%2^(i+1) :=
  meter.read honest _ _ _ (fun j l => h.all j (by omega))

end Rule30.LampStop.Carrier29.Meter
