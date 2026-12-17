import Rule30.TrackFlagWalkTicket
import Rule30.TrackFlagWalkTriangle

/-! Each epoch consumes eight more moving rays, whether or not
its label offers a trial. Repeated labels give arbitrarily late
appointments without ever returning to a previously crossed ray. -/
namespace Rule30.TrackFlag.Walk
open Rotor.Front.Pair.Compass
open Queue (panel)
open TrackPairRead
open TrackPairRead.Serial (proposal label)
open Glide (P pos wide)
open Pulse (Word)
set_option Elab.async false
set_option maxHeartbeats 2000000

def duration (e : Nat) := 4*(e+1)
def depth (e : Nat) := 2*duration e
def ray (e : Nat) : Int := -2-↑(depth e)
def exponent (e : Nat) := 16*(e+1)
def cycle (e : Nat) := 2^(exponent e)
def edge (p : CTS.Program) (e : Nat) := P p*cycle e
def epoch (p : CTS.Program) (t : Nat) := (t/P p).log2/16-1

def plan (p : CTS.Program) (e : Nat) := proposal (label (panel p) (ticket (panel p) e))
def valid (p : CTS.Program) (e : Nat) :=
  ticket (panel p) e=Serial.base (panel p) (label (panel p) (ticket (panel p) e)) ∧
    (written p (plan p e)).length≤(plan p e).length

instance (p : CTS.Program) (e : Nat) : Decidable (valid p e) := by
  unfold valid
  infer_instance

def request (p : CTS.Program) (e : Nat) : Option (Nat × Nat) :=
  if valid p e then
    some (delay (plan p e) (written p (plan p e)),height (plan p e).length)
  else none

def phase (e : Nat) (f : Option (Nat × Nat)) :=
  match f with
  | some (s,h) => 3*cycle e+s-h
  | none => 3*cycle e

def date (p : CTS.Program) (e : Nat) := P p*phase e (request p e)
def finish (p : CTS.Program) (e : Nat) := date p e+duration e

variable {p : CTS.Program} {e t : Nat}

theorem scale (g : valid p e) :
    size (panel p) (3*(plan p e).length)<e := by
  have h := (Serial.room (panel p) (label (panel p) (ticket (panel p) e))).2
  exact Nat.lt_of_lt_of_le h.1 (Nat.le_trans h.2 (Nat.le_trans (Nat.le_of_eq g.1.symm) (ticketLe (panel p) e)))

theorem small (g : valid p e) : height (plan p e).length≤e := by
  have a := scale g
  unfold size at a
  rw [Nat.pow_add] at a
  have b := Nat.le_mul_of_pos_left (2^(3*(plan p e).length)*2^2) (pos p)
  unfold height
  unfold P at b
  omega

theorem enough (g : valid p e) : 3*(plan p e).length+3≤exponent e := by
  have a := small g
  have b := Nat.lt_two_pow_self (n:=3*(plan p e).length)
  unfold exponent height at *
  omega

theorem abundant (e : Nat) : exponent e<cycle e := Nat.lt_two_pow_self

theorem onTime (p : CTS.Program) (e : Nat) :
    2*cycle e≤phase e (request p e) ∧ phase e (request p e)≤4*cycle e := by
  unfold request
  split
  · rename_i h
    have a := small h
    have b := abundant e
    have f := Serial.delayLimit (h:=plan p e) (v:=written p (plan p e)) h.2
    unfold exponent at b
    rw [phase]
    omega
  rw [phase]
  omega

theorem period (p : CTS.Program) (e : Nat) :
    2*edge p e≤date p e ∧ date p e≤4*edge p e := by
  obtain ⟨a,b⟩ := onTime p e
  have g := Nat.mul_le_mul_left (P p) a
  have h := Nat.mul_le_mul_left (P p) b
  rw [Nat.mul_left_comm] at g
  rw [Nat.mul_left_comm (P p) 4] at h
  exact ⟨g,h⟩

theorem spacious (p : CTS.Program) (e : Nat) : 16*(e+1)<edge p e :=
  Nat.lt_of_lt_of_le (abundant e) (Nat.le_mul_of_pos_left _ (pos p))

theorem growth (p : CTS.Program) (e : Nat) :
    edge p (e+1)=edge p e*65536 := by
  unfold edge cycle exponent
  rw [Nat.mul_add 16 (e+1) 1,Nat.mul_one,Nat.pow_add,←Nat.mul_assoc]

theorem window (p : CTS.Program) (e : Nat) :
    edge p e+10<date p e ∧ finish p e+16<edge p (e+1) := by
  have g := period p e
  have a := spacious p e
  rw [growth,finish,duration]
  omega

theorem late (p : CTS.Program) (h : Word) (cut : Nat)
    (g : (written p h).length≤h.length) :
    ∃e,cut<date p e ∧ valid p e ∧ plan p e=h := by
  let z := List.replicate cut false++true::h
  let e := Serial.base (panel p) z
  have t : ticket (panel p) e=e := retained _ _
  have y : label (panel p) e=z := Serial.valid (Serial.room (panel p) z).1
  have k : plan p e=h := by rw [plan,t,y];exact Serial.returns _ _
  have u := (Serial.room (panel p) z).2.2
  have f : height z.length≤Serial.width (panel p) z.length :=
    Nat.le_mul_of_pos_left _ (by unfold Serial.scale;omega)
  have m : cut<height z.length := Nat.lt_of_le_of_lt
    (show cut≤3*z.length by simp [z];omega) Nat.lt_two_pow_self
  refine ⟨e,?_,⟨by rw [t,y],by rwa [k]⟩,k⟩
  change _≤e at u
  have := window p e
  have := spacious p e
  omega

end Rule30.TrackFlag.Walk
