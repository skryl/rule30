import Rule30.CopperRondoResult
import Rule30.DoubleRelayBobbinTrackLatchBellReturns

/-! A self-delimiting prefix of at most three bits normalizes the literal input clock modulo seven. The encoded orbits retain the separation of TrackOrigin. -/
namespace Rule30.Copper.Solo
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass hiding gap
open HiddenTile.Ivy.Fifo (Word cursor line)
open Track (High)
open Track.Latch (machine Emitter initial seed table)
open Track.Latch.Clock (trace)
open Track.Latch.Bell (Tuned tick weight Adj valid Honest dates)
open TrackClock (gap starts strobes)
open ForwardLoom.Spur (heads)
open ForwardLoom.B75
open Rondo (Slot)
open Track.Latch.Bell (pin epoch rounds)
set_option Elab.async false
set_option maxRecDepth 6200

variable {P v : Word} {H : Prop} {i j k : Nat}

open TrackOrigin (literal board)
open Queue (Panel)

def fill (n : Nat) := (4-n%3)%3
def pack (w : Word) := List.replicate (fill w.length) false ++ true::w
def decode (w : Word) := (w.dropWhile (!·)).tail

private theorem erase (w : Word) (n : Nat) :
    decode (List.replicate n false ++ true::w)=w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append]
    exact ih

theorem restored (w : Word) : decode (pack w)=w := erase _ _

theorem limited (w : Word) :
    (pack w).length≤w.length+3 ∧ ((pack w).length+1)%3=0 := by
  rw [pack,List.length_append,List.length_replicate,List.length_cons,fill]
  omega

def installation (p : CTS.Program) : Encoding where
  left := (literal p).left
  right := (literal p).right
  start w := (literal p).start (pack w)
  data w := (literal p).data (pack w)

theorem finite (p : CTS.Program) (w : Word) :
    (installation p).left.bits=[false] ∧ (installation p).right.bits=[false] ∧
      (installation p).data w=[true,false]++pack w++Queue.data p++[true] :=
  TrackOrigin.compact p (pack w)

theorem origin (p : CTS.Program) (w : Word) :
    (installation p).row w=(literal p).row (pack w) := rfl

theorem isolated {p : CTS.Program} {s t : Nat} {d : Int}
    (h : TrackOrigin.Match (run ((installation p).row v) s) (run ((installation p).row P) t) d) :
    v=P ∧ s=t ∧ d=0 := by
  rw [origin,origin] at h
  obtain ⟨e,q⟩ := TrackOrigin.neverMeet h
  exact ⟨(restored v).symm.trans ((congrArg decode e).trans (restored P)),q⟩

def plate (p : CTS.Program) (w : Word) : Panel := TrackOrigin.board p (pack w)
def scale (w : Word) := 2^((pack w).length+1)

theorem period (p : CTS.Program) (w : Word) : (plate p w).P=scale w*(Queue.panel p).P :=
  TrackOrigin.scale p (pack w)

theorem aligned (w : Word) : scale w%7=1 := by
  obtain ⟨k,e⟩ := Nat.dvd_of_mod_eq_zero (limited w).2
  rw [scale,e,TrackClock.eight]

/-- Whole tap periods of deliberate extra wait, indexed by command phase. -/
def waits (p : Nat) := [0,4,3,4,2,1,1,2][p]?.getD 0

def pause (i : Nat) := 2^(3*i+2)*waits (i%8)

theorem bounded (i : Nat) : pause i≤16*2^(3*i) := by
  have u : waits (i%8)≤4 := (by decide : ∀p : Fin 8,waits p.val≤4) ⟨_,by omega⟩
  rw [pause,Nat.pow_add,show (2:Nat)^2=4 from rfl]
  have e := Nat.mul_le_mul_left (2^(3*i)*4) u
  omega

end Rule30.Copper.Solo
