import Rule30.BobbinEchoResult

/-! The startup depends on two operands in five literal slots. The other cells are common. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Contact
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Queue.Binary (age body)
open Queue.Tower.Sentry.Canal hiding First first
open Watched.Control.Motion.Vault.Ray (walk)
open Ruler (frame)
open Crossing (alarm reports pin)
open Echo (front)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

variable {x y : Row} {a b c d : Bool} {w : Word} {i j k m n p s t : Nat}

def delay (n : Nat) := 35616+2048*n
def ready (n : Nat) := Crossing.due (delay n)
def arrival (n : Nat) := ready n+21
def base (n : Nat) := Crossing.base (delay n)
def write := 278390528
def read := 289400576
def bit (n t : Nat) := (↑t:Int)-↑(arrival n)

def bits (a b : Bool) := 433542829279109950 ^^^ (64*(!a).toNat) ^^^ (184*(!b).toNat)
def part (a b : Bool) :=
  if a then if b then 433542797550762289 else 433542797550762406
  else if b then 433542797550762329 else 433542797550762438

theorem timing (n : Nat) :
    ready n=312738048+16777216*n ∧ arrival n=312738069+16777216*n ∧
    write<read ∧ read<ready n := by
  unfold arrival ready delay write read
  rw [(Crossing.appointment _).1]
  omega

theorem inputs (a b : Bool) :
    (bits a b).testBit 3=b ∧ (bits a b).testBit 4=b ∧ (bits a b).testBit 5=b ∧
    (bits a b).testBit 6=(!a) ∧ (bits a b).testBit 7=(!b) ∧
    bits a b >>> 8=bits true true >>> 8 ∧ bits a b >>> 39=788609 ∧
    (∀ j : Fin 3,(bits a b).testBit j.val=(bits true true).testBit j.val) := by
  cases a <;> cases b <;> decide +kernel

theorem early (a b : Bool) (j : Fin 21) :
    let x := walk (part a b) j.val
    ¬(x.testBit (21-j.val)=false ∧ x.testBit (21-j.val+1)=true ∧
      x.testBit (21-j.val+2)=true) := by
  decide +revert +kernel

theorem last (a b : Bool) :
    let x := walk (part a b) 21
    x.testBit 0=(a && b) ∧ x.testBit 1=true ∧ x.testBit 2=true := by
  cases a <;> cases b <;> decide +kernel

end Rule30.ForwardLoom.Bobbin.Fifo.Contact
