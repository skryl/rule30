import Rule30.CopperForteLaunch

/-! Move the common calibration residue into an interval chosen by prefix census. The selected physical rank keeps exactly the same polarity. -/
namespace Rule30.Copper.Forte
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal hiding extra
open Pulse (Word)
open Ruler (frame)
open Track.Latch.Pair (payload)
open GuardFork (Socket)
open Chant (program)
open Track (Lane Sym)
open Track.Mirror (X Y Letter extra)
open Track.Latch.Script (alphabet controller)
open Track.Latch.Silence (front_pick selected_at)
open Track (Triple High)

set_option Elab.async false
set_option maxRecDepth 6200

def unit (k L : Nat) := 2^(k+7+L)
def moment (k L t : Nat) := 16*unit k L + t%2^(k+2)
def date (a b : Nat) := moment (Verse.chosen a b) (length a b) (Scale.date a b)
def socket (a b : Nat) := Verse.host a b (date a b)
def geometry (r : Nat) := socket (Scale.parameters r).1 (Scale.parameters r).2
def code := Scale.build geometry

theorem period (q : Socket) (u : Word) (t n : Nat) :
    Unison.measure q u (t+2^(q.command+2)*n)=Unison.measure q u t := by
  rw [Unison.measure,Unison.measure,←Nat.add_assoc,Nat.pow_succ 2 (q.command+1),
    Nat.mul_assoc (2^(q.command+1)),Socket.ray,q.clock.stride,decide_eq_false (by omega),
    Bool.xor_false]

theorem retimed (q : Socket) (u : Word) (t L : Nat) :
    Unison.measure q u (moment q.command L t)=Unison.measure q u t := by
  let k := q.command
  obtain ⟨d,e⟩ : 2^(k+2) ∣ 16*unit k L := by
    apply Nat.dvd_mul_left_of_dvd
    exact Nat.pow_dvd_pow 2 (by omega)
  have f : moment q.command L t=t%2^(k+2)+2^(k+2)*d := by rw [moment,Nat.add_comm,←e]
  have g := period q u (t%2^(k+2)) (t/2^(k+2))
  rw [Nat.mod_add_div] at g
  rw [f,period,g]

theorem calibrated {a b : Nat} {v : Bool} (h : Scale.Valid a b v) :
    Unison.measure (socket a b) (Verse.tape a b v) (date a b)=v := by
  have p := (Scale.calibration h).2
  rw [Scale.socket,Verse.sameClock] at p
  rw [socket,Verse.sameClock]
  have g := retimed (Verse.host a b 0) (Verse.tape a b v) (Scale.date a b) (length a b)
  exact g.trans p

theorem bounds (k L t : Nat) :
    16*unit k L≤moment k L t ∧ moment k L t<17*unit k L := by
  have p := Nat.mod_lt t (Nat.two_pow_pos (k+2))
  have u : 2^(k+2)≤unit k L := Nat.pow_le_pow_right (by decide) (by omega)
  unfold moment;omega

theorem installed (u : Word) : code.row u=Chant.board (geometry u.length) u :=
  Scale.assembled geometry u

end Rule30.Copper.Forte
