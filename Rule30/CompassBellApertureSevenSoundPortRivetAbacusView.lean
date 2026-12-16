import Rule30.CompassBellApertureSevenSoundPortRivetAbacusFlags

/-! Read each preterminal display from a single row. Taps
supply all payload and occupancy values. The indices depend
only on the number of blocks and the command number. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Abacus
open Compass.Pulse (Word)
open Tally (slot)

def raw (x : Row) (m t i : Nat) : Word :=
  let r := mark x m t i
  [r 5,r 6,r 7,r 8,r 4,!r 4,r 9]

def output (x : Row) (m t i n : Nat) : Word :=
  let r := mark x m t i
  (if 5≤n then slot (r 2) (r 5) else []) ++
    (if 6≤n then slot (r 0) (r 6) else [])

def deck (x : Row) (m t i : Nat) :=
  (List.range' i (m-i)).flatMap (raw x m t)
def store (x : Row) (m t i n : Nat) :=
  (List.range' i n).flatMap (fun j=>output x m t j 7)

def prior (x : Row) (m t : Nat) :=
  let r := tap x m t
  slot (!r 11) (r 30) ++ slot (r 17) (r 30) ++ [r 29]

def head (x : Row) (m t : Nat) : Nat → Word
  | 0 => [tap x m t 11,tap x m t 17,tap x m t 22] ++ deck x m t 0
  | 1 => [tap x m t 17,tap x m t 29] ++ deck x m t 0 ++
      slot (!tap x m t 11) (tap x m t 30)
  | _ => [tap x m t 29] ++ deck x m t 0 ++
      slot (!tap x m t 11) (tap x m t 30) ++ slot (tap x m t 17) (tap x m t 30)

def frames (x : Row) (m t i r : Nat) :=
  (raw x m t i).drop r ++
    (deck x m t (i+1) ++ prior x m t ++ store x m t 0 i) ++ output x m t i r

def staging (x : Row) (m t : Nat) := prior x m t ++ store x m t 0 m

def one (x : Row) (m t : Nat) :=
  let r := tap x m t
  slot (r 10) (r 30) ++ slot (!r 9) (r 29) ++ store x m t 0 m ++
    slot (r 9) (r 30) ++ slot (r 9) (r 30) ++ slot (r 9) (r 29)

def two (x : Row) (m t : Nat) :=
  let r := tap x m t
  slot (r 10) (r 29) ++ store x m t 0 m ++ slot (!r 10) (r 30) ++
    slot (!r 10) (r 9)

def flight (x : Row) (m t j : Nat) :=
  store x m t j (m-j) ++ [!x (place m j+50)]

def earlyView (x : Row) (m t k : Nat) :=
  if k<3 then head x m t k
  else if k<start m then frames x m t ((k-3)/7) ((k-3)%7)
  else if k=start m then staging x m t
  else if k=start m+1 then one x m t else two x m t

end Abacus

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
