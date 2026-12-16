import Rule30.CompassQueueFlareReelTwinGate

/-! A single decoder on sites 2, 7, 9, 21 across three consecutive rows. It receives no source input, command number, counter or intervention history. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel.Twin

open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Drift.Scan (yes date)
open Spool (first_step first_zero second_step second_zero)
open Center (word_bit)
open Center.Reverse (word short)
set_option Elab.async false

open Packet (Has evolve)
variable {f : Nat → Row} {d k m i j t r s : Nat} {x : Row}
open Latch (Pool Round)
variable {a b : Bool}

def trio (x : Row) := (x 2).toNat+2*(x 7).toNat+4*(x 9).toNat
def nibble (x : Row) := trio x+8*(x 21).toNat
def tag (x y z : Row) := 256*trio z+16*trio y+trio x
def key (x y z : Row) := 256*nibble z+16*nibble y+nibble x

/-- Finite opening table. The newest nibble is written first. -/
def opening : Nat → Cfg
  | 0x07b => low [false,true,false,true]
  | 0x0b1 => low [true,false,false,true]
  | 0x0d5 => low [true,false,false,false]
  | 0x0f1 => low [false,true,false,false]
  | 0x13b => low [false,true,false,true]
  | 0x393 => high [false,false,true]
  | 0x3b0 => low [false,true,false,true]
  | 0x3c9 => high [false,false,false]
  | 0x3d5 => high [false]
  | 0x3f2 => low [false,true,true,false]
  | 0x3f4 => low [true,false,false,true]
  | 0x477 => low [false,false,false,true]
  | 0x4ff => low [false,true,false,false]
  | 0x596 => high [true,false,true]
  | 0x6d1 => low [false,true,false,true]
  | 0x747 => high [false,false,true]
  | 0x7f0 => high [false,false,true,false,false]
  | 0x7f6 => low [true,false,true,false]
  | 0x937 => low [false,true]
  | 0x93f => low [false,false,false,true]
  | 0xb07 => high [true,false,true]
  | 0xb13 => high [true,true,false]
  | 0xb50 => high [false,false,false,false,false]
  | 0xb93 => high [true]
  | 0xc95 => low [false,false,false,false]
  | 0xd13 => high [true,false,true]
  | 0xd53 => low [false,false]
  | 0xd57 => high [false,true,false,false,false]
  | 0xf13 => high [false,false,true,false,false]
  | 0xf4f => high [true,false,false]
  | 0xf70 => high [true,false,false]
  | _ => low []

/-- A fixed time-independent reader. High nibbles 0x1, 0x5 and 0x7
distinguish recurring contacts when their history also matches. -/
def decode (x y z : Row) : Cfg :=
  if !y 2 && !z 2 then low [] else
  match tag x y z with
  | 0x165 => low [false,true,false,true]
  | 0x516 => high [true,false,true]
  | 0x116 => high [false,false,true]
  | 0x703 => low [false,true]
  | 0x777 => high [true]
  | 0x377 => high [false]
  | _ => opening (key x y z)

def read (f : Nat → Row) (t : Nat) := decode (f (t-2)) (f (t-1)) (f t)

def contact : Nat → Nat
  | 0 => 2
  | 1 => 4
  | 2 => 5
  | 3 => 7
  | 4 => 11
  | 5 => 12
  | 6 => 14
  | _ => 15

def headSite : Nat → Int
  | 0 => 14
  | 1 => 10
  | 2 => 13
  | 3 => 17
  | 4 => 2
  | 5 => 21
  | 6 => 7
  | _ => 21

def pairTime (k : Nat) := 17+22*k
def stamp (f : Nat → Row) (j : Nat) :=
  if j<8 then contact j else
  let t := pairTime ((j-8)/2)
  if j%2=0 then t else Latch.highAt f t
def inspect (f : Nat → Row) (j : Nat) := read f (stamp f j)
def sameState (x : Cfg) := (x.phase.val,x.tape)

theorem injective {x y : Cfg} (e : sameState x=sameState y) : x=y := by
  cases x;cases y
  simp only [sameState,Prod.mk.injEq] at e
  congr
  · exact Fin.ext e.1
  exact e.2

theorem columns {x y z u v w : Row}
    (h : ∀s,s=2 ∨ s=7 ∨ s=9 ∨ s=21 → x s=u s ∧ y s=v s ∧ z s=w s) :
    decode x y z=decode u v w := by
  simp only [decode,key,tag,trio,nibble,
    (h 2 (by decide)).1,(h 2 (by decide)).2.1,(h 2 (by decide)).2.2,
    (h 7 (by decide)).1,(h 7 (by decide)).2.1,(h 7 (by decide)).2.2,
    (h 9 (by decide)).1,(h 9 (by decide)).2.1,(h 9 (by decide)).2.2,
    (h 21 (by decide)).1,(h 21 (by decide)).2.1,(h 21 (by decide)).2.2]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel.Twin
