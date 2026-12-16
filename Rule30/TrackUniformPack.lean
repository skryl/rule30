import Rule30.TrackTripletSupply
import Rule30.TrackOriginClock

namespace Rule30.TrackUniform
open DoubleRelay.Bobbin.Track
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass.Queue
open HiddenTile.Ivy.Fifo (Word line cursor)
open ForwardLoom.Spur
open TrackClock
open Latch (table)
open TrackTriplet (init first moment arm samples stream rest arrival pulses)
open TrackChime (adjust)
open TrackOrigin (board literal)
open Walker (Hands)
set_option Elab.async false

variable {P w u v : Word} {i j k d m n : Nat} {b : Bool} {H : Prop}

/-- Prefix the literal input with a short delimiter to fix the clock residue.
The X-encoding is used by the read schedule only. -/
def pad (w : Word) := (22-w.length%12)%12
def pack (w : Word) := List.replicate (pad w) false ++ true::w

def row (P w : Word) := (literal (table P)).row (pack w)
def gate (P w : Word) := board (table P) (pack w)

theorem size (w : Word) :
    w.length<(pack w).length ∧ (pack w).length≤w.length+12 ∧
    ((pack w).length+1)%12=0 := by
  simp only [pack,pad,List.length_append,List.length_replicate,List.length_cons]
  omega

theorem layout (P w : Word) :
    (literal (table P)).data (pack w) =
        [true,false] ++ pack w ++ data (table P) ++ [true] :=
  (TrackOrigin.compact _ _).2.2

theorem unique (s : pack u=pack v) : u=v := by
  have h (w : Word) (i : Nat) :
      (List.replicate i false ++ true::w).dropWhile (!·)=true::w := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [List.replicate_succ,List.cons_append]
      exact ih
  have a := congrArg (List.dropWhile (!·)) s
  rw [pack,pack,h,h] at a
  exact (List.cons.inj a).2

theorem separate {s t : Nat} {l : Int}
    (x : TrackOrigin.Match (run (row P u) s) (run (row P v) t) l) :
    u=v ∧ s=t ∧ l=0 := by
  obtain ⟨e,a,b⟩ := TrackOrigin.neverMeet x
  exact ⟨unique e,a,b⟩

theorem period (P w : Word) :
    (gate P w).P=2^((pack w).length+1)*(panel (table P)).P :=
  TrackOrigin.scale _ _

theorem residue (P w : Word) : (gate P w).P%35=11 := by
  rw [period,Nat.mul_mod,TrackChime.twelve (size w).2.2,TrackTriplet.common]

theorem lattice (P w : Word) : 2097152 ∣ (gate P w).P := by
  rw [period,TrackTriplet.ticks]
  exact Nat.dvd_mul_left_of_dvd (by
    rw [show 192*P.length+284=21+(192*P.length+263) by omega,Nat.pow_add]
    exact Nat.dvd_mul_right (2^21) _) _

end Rule30.TrackUniform
