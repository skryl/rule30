import Rule30.CompassBellApertureSevenSoundPortRivetRailSignal
import Rule30.CompassBellApertureSevenSoundPortRivetTallySignal

/-! A fixed eight-phase cyclic tag system. Its first generation
writes one eight-letter block per input. A generated high writes
four zeros. After those zeros a sentinel writes one decisive bit. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Octave
open Compass.Pulse (Word)
open Flare.Focus.Path (state plus)

abbrev Ink := Bool × Bool
def bits : Ink := (false,true)
def stock (s : Ink) (d : Bool) : Word := [s.1,s.1,s.1,s.1,d,!d,s.1,s.1]
def fresh (s : Ink) (d : Bool) : Word := [d,s.1,s.1,s.1,s.1,s.1,s.1,s.1]
def last (s : Ink) : Word := [s.1,s.1,s.1,s.1,s.1,s.1,s.2,s.1,
                            s.1,s.2,s.1,s.1,s.1,s.1,s.1,s.1]
def four (s : Ink) : Word := [s.1,s.1,s.1,s.1]
def spent (s : Ink) (d : Bool) := if d then four s else []
def tail (s : Ink) : Word := [s.1,s.2]
def loop : Word := [false,false,false,false,false,false,false,true]

def program : CTS.Program := ⟨8,by decide,fun i=>match i.val with
  | 0 => four bits
  | 1 => [true]
  | 2 => [true]
  | 3 => loop
  | 4 => fresh bits true
  | 5 => fresh bits false
  | 6 => [false]
  | _ => loop⟩

def cfg (k : Nat) (v : Word) : CTS.Config program :=
  ⟨⟨k%8,Nat.mod_lt _ (by decide)⟩,v⟩
def input (s : Ink) (w : Word) := w.flatMap (stock s) ++ last s
def second (s : Ink) (w : Word) := w.flatMap (fresh s) ++ tail s
def third (s : Ink) (w : Word) := w.flatMap (spent s) ++ [s.2]
def current (w : Word) := state program (input bits w)
def halt (w : Word) := Halts CTS.next CTS.halted (CTS.initial program (input bits w))
def start (m : Nat) := 8*m+16
def batch (m : Nat) := start m+8*m+2
def count (w : Word) := 4*w.count true
def signal (w : Word) := batch w.length+count w
def finish (w : Word) := signal w+2
def datum (w : Word) := !Rail.odd w

def writes (s : Ink) (d : Bool) (r : Nat) :=
  (if 5≤r ∧ d=true then fresh s s.2 else []) ++
  (if 6≤r ∧ d=false then fresh s s.1 else [])
def block (s : Ink) (d : Bool) (v : Word) (r : Nat) :=
  (stock s d).drop r ++ v ++ writes s d r
def close (s : Ink) (v : Word) (r : Nat) :=
  (last s).drop r ++ v ++ (if 7≤r then [s.1] else []) ++ (if 10≤r then [s.2] else [])
def gate (s : Ink) (a d : Bool) (v : Word) (r : Nat) :=
  (fresh s a).drop r ++ v ++ (if 1≤r then spent s d else [])

theorem add (w : Word) (i j : Nat) :
    current w (i+j)=iterateSource CTS.next (current w i) j := plus _ _ _

theorem blocks (s : Ink) (d : Bool) (r : Nat) :
    (stock s d).length=8 ∧ (fresh s d).length=8 ∧
    (four s).length=4 ∧ (last s).length=16 ∧ (tail s).length=2 ∧
    (loop.drop r).length=8-r := by simp [stock,fresh,four,last,tail,loop]

end Octave

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
