import Rule30.TrackChimeCrossbarPad

namespace Rule30.TrackChime.Crossbar
open Rule30.DoubleRelay.Bobbin.Track hiding frame
open Rule30.DoubleRelay.Bobbin
open Rule30.HiddenTile.Ivy.Fifo (Word)
open Rule30.Quick.Seven.Library
open Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1024
set_option maxRecDepth 6000
open Spindle (P)
open Weave (Machine State)

/-! Two independent cells of the literal input feed both the
physical steering gate and the fixed eight-rule Latch. -/

def rail : Word := [true,true,false,false,true,true,false,true,
  false,false,false,false,true,true,false,false]
def patch (a b : Bool) : Word := [a,true,false,false,b,false,false,true,true,
  false,false,false,false,false,false,false,false,false,false,false,true,
  false,false,false,true,false,false,false,true]
def marker := Steer.Motor.header
def face := rail ++ marker

def L (m : Nat) := 191*4^m
def chunk (a b : Bool) := face ++ patch a b ++ Z 1022
def input (m : Nat) (a b : Bool) := chunk a b ++ Z (1024*(L m-1))

theorem many (m : Nat) : 191+m≤L m := by
  induction m with
  | zero => decide
  | succ m ih => unfold L at *;rw [Nat.pow_succ];omega

theorem grows (m : Nat) : L (m+1)=4*L m := by unfold L;rw [Nat.pow_succ];omega

theorem remainder (m : Nat) : L m%3=2 := by
  induction m with
  | zero => decide
  | succ m ih => rw [grows];omega

theorem width (m : Nat) (a b : Bool) : (input m a b).length=73+1024*L m := by
  rw [input,List.length_append,Z_length,show (chunk a b).length=1097 by rfl]
  have := many m;omega

def active : State := (true,[false,false,false,false,false,true,false,false,true,false])
def result (d : Bool) : State := if d then (false,[false]) else active

set_option maxHeartbeats 10000000
set_option maxRecDepth 32000

def sparse (s : State) (n : Nat) : Nat → State
  | 0 => stretch s n
  | k+1 => sparse ((Latch.machine P).turn (stretch s (n%2))) (n/2) k

theorem sparse_eq (s : State) (n k : Nat) :
    (Latch.machine P).state (stretch s n) k=sparse s n k := by
  induction k generalizing s n with
  | zero => rfl
  | succ k ih =>
    have e : stretch s n=stretch (stretch s (n%2)) (2*(n/2)) := by
      simp only [stretch,List.append_assoc,←Z_add,show n%2+2*(n/2)=n by omega]
    rw [sparse,e,Nat.add_comm,Machine.advance,Machine.state,Machine.state,one,ih]

def part (p : Bool) (w n : Nat) : State := (p,List.ofFn (fun i : Fin n => w.testBit i.val))

theorem tiny (a b : Bool) : (Latch.machine P).state (false,chunk a b) 10=
    stretch (result (a&&b)) 1 := by
  rw [show (false,chunk a b)=stretch (false,face ++ patch a b) 1022 by rfl,sparse_eq]
  cases a <;> cases b
  · rw [sparse,show (Latch.machine P).turn (stretch (false,face ++ patch false false) (1022%2))=
        part true 0x2a0806f045 38 by decide +kernel,show 1022/2=511 by rfl]
    rw [sparse,show (Latch.machine P).turn (stretch (part true 0x2a0806f045 38) (511%2))=
        part false 0x24924240924900 55 by decide +kernel,show 511/2=255 by rfl]
    rw [sparse,show (Latch.machine P).turn (stretch (part false 0x24924240924900 55) (255%2))=
        part false 0x2488490 28 by decide +kernel,show 255/2=127 by rfl]
    rw [sparse,show (Latch.machine P).turn (stretch (part false 0x2488490 28) (127%2))=
        part true 0x824 15 by decide +kernel,show 127/2=63 by rfl]
    rw [sparse,show (Latch.machine P).turn (stretch (part true 0x824 15) (63%2))=
        part true 0x9090 18 by decide +kernel,show 63/2=31 by rfl]
    rw [sparse,show (Latch.machine P).turn (stretch (part true 0x9090 18) (31%2))=
        part false 0x24120 20 by decide +kernel,show 31/2=15 by rfl]
    rw [sparse,show (Latch.machine P).turn (stretch (part false 0x24120 20) (15%2))=
        part true 0x90 11 by decide +kernel,show 15/2=7 by rfl]
    rw [sparse,show (Latch.machine P).turn (stretch (part true 0x90 11) (7%2))=
        part true 0x120 11 by decide +kernel,show 7/2=3 by rfl]
    rw [sparse,show (Latch.machine P).turn (stretch (part true 0x120 11) (3%2))=
        part true 0x90 11 by decide +kernel,show 3/2=1 by rfl]
    rw [sparse,show (Latch.machine P).turn (stretch (part true 0x90 11) (1%2))=
        part true 0x120 11 by decide +kernel,show 1/2=0 by rfl]
    decide +kernel
  · rw [sparse,show (Latch.machine P).turn (stretch (false,face ++ patch false true) (1022%2))=
        part true 0x2a0a06f045 38 by decide +kernel,show 1022/2=511 by rfl]
    rw [sparse,show (Latch.machine P).turn (stretch (part true 0x2a0a06f045 38) (511%2))=
        part false 0x492484920924900 60 by decide +kernel,show 511/2=255 by rfl]
    rw [sparse,show (Latch.machine P).turn (stretch (part false 0x492484920924900 60) (255%2))=
        part true 0x24890490 31 by decide +kernel,show 255/2=127 by rfl]
    rw [sparse,show (Latch.machine P).turn (stretch (part true 0x24890490 31) (127%2))=
        part true 0x484890120 36 by decide +kernel,show 127/2=63 by rfl]
    rw [sparse,show (Latch.machine P).turn (stretch (part true 0x484890120 36) (63%2))=
        part false 0x904890090 39 by decide +kernel,show 63/2=31 by rfl]
    rw [sparse,show (Latch.machine P).turn (stretch (part false 0x904890090 39) (31%2))=
        part false 0x12104 20 by decide +kernel,show 31/2=15 by rfl]
    rw [sparse,show (Latch.machine P).turn (stretch (part false 0x12104 20) (15%2))=
        part true 0x112 11 by decide +kernel,show 15/2=7 by rfl]
    rw [sparse,show (Latch.machine P).turn (stretch (part true 0x112 11) (7%2))=
        part true 0x24 11 by decide +kernel,show 7/2=3 by rfl]
    rw [sparse,show (Latch.machine P).turn (stretch (part true 0x24 11) (3%2))=
        part true 0x90 11 by decide +kernel,show 3/2=1 by rfl]
    rw [sparse,show (Latch.machine P).turn (stretch (part true 0x90 11) (1%2))=
        part true 0x120 11 by decide +kernel,show 1/2=0 by rfl]
    decide +kernel
  · rw [sparse,show (Latch.machine P).turn (stretch (false,face ++ patch true false) (1022%2))=
        part true 0x2a0886f045 38 by decide +kernel,show 1022/2=511 by rfl]
    rw [sparse,show (Latch.machine P).turn (stretch (part true 0x2a0886f045 38) (511%2))=
        part false 0x492484890924900 60 by decide +kernel,show 511/2=255 by rfl]
    rw [sparse,show (Latch.machine P).turn (stretch (part false 0x492484890924900 60) (255%2))=
        part true 0x24884490 31 by decide +kernel,show 255/2=127 by rfl]
    rw [sparse,show (Latch.machine P).turn (stretch (part true 0x24884490 31) (127%2))=
        part true 0x484890120 36 by decide +kernel,show 127/2=63 by rfl]
    rw [sparse,show (Latch.machine P).turn (stretch (part true 0x484890120 36) (63%2))=
        part false 0x904890090 39 by decide +kernel,show 63/2=31 by rfl]
    rw [sparse,show (Latch.machine P).turn (stretch (part false 0x904890090 39) (31%2))=
        part false 0x12104 20 by decide +kernel,show 31/2=15 by rfl]
    rw [sparse,show (Latch.machine P).turn (stretch (part false 0x12104 20) (15%2))=
        part true 0x112 11 by decide +kernel,show 15/2=7 by rfl]
    rw [sparse,show (Latch.machine P).turn (stretch (part true 0x112 11) (7%2))=
        part true 0x24 11 by decide +kernel,show 7/2=3 by rfl]
    rw [sparse,show (Latch.machine P).turn (stretch (part true 0x24 11) (3%2))=
        part true 0x90 11 by decide +kernel,show 3/2=1 by rfl]
    rw [sparse,show (Latch.machine P).turn (stretch (part true 0x90 11) (1%2))=
        part true 0x120 11 by decide +kernel,show 1/2=0 by rfl]
    decide +kernel
  · rw [sparse,show (Latch.machine P).turn (stretch (false,face ++ patch true true) (1022%2))=
        part true 0x2a0a86f045 38 by decide +kernel,show 1022/2=511 by rfl]
    rw [sparse,show (Latch.machine P).turn (stretch (part true 0x2a0a86f045 38) (511%2))=
        part false 0x9249092490924900 65 by decide +kernel,show 511/2=255 by rfl]
    rw [sparse,show (Latch.machine P).turn (stretch (part false 0x9249092490924900 65) (255%2))=
        part false 0x49124490 33 by decide +kernel,show 255/2=127 by rfl]
    rw [sparse,show (Latch.machine P).turn (stretch (part false 0x49124490 33) (127%2))=
        part false 0x94a4 17 by decide +kernel,show 127/2=63 by rfl]
    rw [sparse,show (Latch.machine P).turn (stretch (part false 0x94a4 17) (63%2))=
        part false 0x62 9 by decide +kernel,show 63/2=31 by rfl]
    rw [sparse,show (Latch.machine P).turn (stretch (part false 0x62 9) (31%2))=
        part false 0x8 5 by decide +kernel,show 31/2=15 by rfl]
    rw [sparse,show (Latch.machine P).turn (stretch (part false 0x8 5) (15%2))=
        part false 0x0 3 by decide +kernel,show 15/2=7 by rfl]
    rw [sparse,show (Latch.machine P).turn (stretch (part false 0x0 3) (7%2))=
        part false 0x0 2 by decide +kernel,show 7/2=3 by rfl]
    rw [sparse,show (Latch.machine P).turn (stretch (part false 0x0 2) (3%2))=
        part true 0x0 2 by decide +kernel,show 3/2=1 by rfl]
    rw [sparse,show (Latch.machine P).turn (stretch (part true 0x0 2) (1%2))=
        part false 0x0 2 by decide +kernel,show 1/2=0 by rfl]
    decide +kernel

theorem ten (m : Nat) (a b : Bool) :
    (Latch.machine P).state (false,input m a b) 10=
      stretch (result (a&&b)) (L m) := by
  rw [show (false,input m a b)=stretch (false,chunk a b) (2^10*(L m-1)) by rfl,scale,tiny]
  simp only [stretch,List.append_assoc,←Z_add,show 1+(L m-1)=L m by have := many m;omega]

end Rule30.TrackChime.Crossbar
