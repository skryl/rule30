import Rule30.QuickStopChimeCut

/-! A five-site moving reader. Every contact uses just one row. Three physical sites give the queue bits and two more distinguish the phase and occupancy. -/
namespace Rule30.Quick.Stop.Free.Port.Cadence.Duplex

open Rotor.Front.Pair.Compass.Queue.Fast (Top)
open Watched.Control.Motion.Vault.Ray (walk)
open Ruler (frame)

abbrev Phase := Fin 3
abbrev Word := List Bool
def table : CTS.Program := ⟨3,by decide,fun i =>
  if i.val=0 then [false] else if i.val=1 then [true] else [false,true]⟩
abbrev Cfg := CTS.Config table
def start (a b : Bool) := CTS.initial table [a,b]
def singleton (b : Bool) : Cfg := ⟨(2:Phase),[b]⟩

-- Five observations on a single row. The moving origin is the third head site.
structure Pins where
  A : Bool
  B : Bool
  C : Bool
  D : Bool
  E : Bool
deriving DecidableEq

def read (x : Row) (s : Int) : Pins := ⟨x (s+5),x (s+1),x s,x (s+2),x (s+6)⟩
def packed (z : Nat) : Pins := ⟨z.testBit 5,z.testBit 1,z.testBit 0,z.testBit 2,z.testBit 6⟩
def key (p : Pins) :=
  32*p.A.toNat+2*p.B.toNat+p.C.toNat+4*p.D.toNat+64*p.E.toNat

def phase (p : Pins) : Phase := match key p with
  | 5 | 7 | 37 | 39 | 99 | 68 => 0
  | 101 | 102 | 69 | 71 | 33 => 1
  | _ => 2

def count (p : Pins) := match key p with
  | 38 | 68 | 66 => 0
  | 5 | 7 | 37 | 39 | 69 | 71 | 36 => 2
  | _ => 1

def head (p : Pins) := if phase p=0 then p.A else if phase p=1 then p.B else p.C
def rear (p : Pins) := if phase p=0 then p.B else p.A
def tape (p : Pins) : Word := match count p with
  | 0 => []
  | 1 => [head p]
  | _ => [head p,rear p]

def decode (p : Pins) : Cfg := ⟨phase p,tape p⟩
def beats (p : Pins) := if phase p=0 then 1 else if phase p=1 then
    (if p.B then 3 else 1) else (if p.C then 28 else 3)
def append (p : Pins) := if head p then table.rules (phase p) else []

theorem read_top {x : Row} {s : Int} {z : Nat} (h : Top x s z) :
    read x s=packed z := by
  unfold read packed
  rw [←h 5,←h 1,←h 0,←h 2,←h 6]
  simp

theorem shifted {x : Row} {s : Int} {z : Nat} (h : Top x s z) (t : Nat) :
    Top (run x t) (s+↑t) (walk z t) := by
  intro i
  have m := h.run t i
  rw [frame,show s+↑i+↑t=s+↑t+↑i by omega] at m
  exact m

end Rule30.Quick.Stop.Free.Port.Cadence.Duplex
