import Rule30.CopperMinuetResult
import Rule30.DoubleRelayBobbinTrackLatchBellStream
import Rule30.DoubleRelayBobbinTrackLatchSpanStep

/-! A second small clock for the high-only stream. The physical scale and every append boundary have residue one modulo five. -/
namespace Rule30.Copper.Rondo
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass hiding gap
open HiddenTile.Ivy.Fifo (Word cursor line)
open Track (High)
open Track.Latch (machine Emitter initial seed table)
open Track.Latch.Clock (trace)
open Track.Latch.Bell (Tuned tick weight Adj valid Honest dates)
open TrackClock (gap starts strobes)
open ForwardLoom.Spur (heads)
set_option Elab.async false
set_option maxRecDepth 6200

variable {P v : Word} {H : Prop} {i j k : Nat}

theorem period (n : Nat) : 2^(4*n)%5=1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ,Nat.pow_add,Nat.mul_mod,ih]

theorem four (n : Nat) (h : n%4=0) : 2^n%5=1 := by
  obtain ⟨m,rfl⟩ := Nat.dvd_of_mod_eq_zero h
  exact period m

theorem scale (P : Word) : (Queue.panel (table P)).P%5=1 := by
  rw [Track.Latch.Bell.clock_size]
  exact four _ (by omega)

def speed (i : Nat) := 2^(3*i)

theorem next (i : Nat) : speed (i+1)=8*speed i := by
  rw [speed,Nat.mul_succ,Nat.pow_add,Nat.mul_comm,speed]

theorem rate (i : Nat) : speed i%5=speed (i%8)%5 := by
  have z : i=8*(i/8)+i%8 := (Nat.div_add_mod i 8).symm
  unfold speed
  conv => lhs; rw [z,Nat.mul_add,Nat.pow_add,Nat.mul_mod,four _ (by omega)]
  rw [Nat.one_mul,Nat.mod_mod]

/-- The fifth-index payload is arbitrary modulo five. -/
def digest (p : Nat) := [3,4,2,1,3,0,0,0][p]?.getD 0

theorem stamp (P : Word) (i : Nat) (h : i%8≠5) :
    Queue.body ((table P).rules (cursor (table P) i))%5=digest (i%8) := by
  have e : i%8=0 ∨ i%8=1 ∨ i%8=2 ∨ i%8=3 ∨ i%8=4 ∨ i%8=6 ∨ i%8=7 := by omega
  have extract (r : Fin (table P).size) :
      (table P).rules r=(List.ofFn (table P).rules)[r.val]?.getD [] := by
    rw [List.getElem?_ofFn,dif_pos r.isLt];rfl
  rw [extract,Track.Latch.rules]
  change Queue.body ((_ : List Word)[i%8]?.getD [])%5=_
  rcases e with e|e|e|e|e|e|e <;> rw [e]
  · change Queue.body [false,false,true,false,false,false,false,false,false,false,false,false]%5=3
    decide +kernel
  · change Queue.body [false,false,false,true,false,false,false,false,false,false,false,false]%5=4
    decide +kernel
  · change Queue.body [true,false,false,false,false,false,false,false]%5=2
    decide +kernel
  · change Queue.body [false,true,false,false,false,false,false,false]%5=1
    decide +kernel
  · change Queue.body Track.Latch.suffix%5=3
    decide +kernel
  · rfl
  · rfl

end Rule30.Copper.Rondo
