import Rule30.CompassQueueFlareResendDrain

/-! The three initial input bits are literal on the first three taps.
The first five moving taps are common across the two installations. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Resend.Drain

open Fast (Clock Top)
open Center.Reverse (word short tail crop)
open Center (word_bit)
open Port (Rest doubleLow)
open Ruler (frame)
set_option Elab.async false
variable {x : Row} {a : Int} {n i j k t u : Nat}

open Pulse (Word)
open Focus.Path (state)
open CTS (halted)
open Binary (age parse Move)

def fuel (b : Bool) := if b then 0x4512478 else 0x4412478
def board (n : Nat) (b : Bool) := Rounds.install n (fuel b)
def code (n : Nat) := Rounds.code n (fun w => fuel (w[2]?.getD false))

variable (n : Nat) (b : Bool)

theorem placed : (code n).row (input b)=board n b := Rounds.encoded ..

theorem top : Top (board n b) (site n) (fuel b) := Rounds.initial n _

theorem ready : Armed (board n b) (site n) :=
  Rounds.armed n (by cases b <;> decide)

theorem rest : Rest (board n b) (site n) :=
  ⟨(ready n b).1,(Rounds.packed (top n b) _).trans (by cases b <;> decide)⟩

def clock := Rounds.clock n (fuel b) 0 26 (Binary.age 0 (input b))
  ((top n b).returns (k:=26) (by cases b <;> decide))

theorem loaded : Binary.Loaded (clock n b) program := by
  have h : (List.ofFn fun i : Fin (Fast.raw program).length =>
      (fuel b).testBit (26+i.val))=Fast.raw program := by cases b <;> decide +kernel
  apply Eq.trans _ h
  change (List.ofFn fun i : Fin (Fast.raw program).length =>
    board n b (site n+↑(26:Nat)+↑i.val))=_
  congr 1
  funext i
  rw [show site n+↑(26:Nat)+↑i.val=site n+↑(26+i.val:Nat) by omega,top n b (26+i.val)]

theorem tap1 : (clock n b).tap 1=site n+23 :=
  (clock n b).locate ((top n b).higher 23) 1 (by
    rw [show (clock n b).P=1 from rfl];cases b <;> decide +kernel)

theorem tap2 : (clock n b).tap 2=site n+22 :=
  (clock n b).locate ((top n b).higher 22) 2 (by
    rw [show (clock n b).P=1 from rfl];cases b <;> decide +kernel)

theorem tap3 : (clock n b).tap 3=site n+20 :=
  (clock n b).locate ((top n b).higher 20) 3 (by
    rw [show (clock n b).P=1 from rfl];cases b <;> decide +kernel)

theorem tap4 : (clock n b).tap 4=site n+19 :=
  (clock n b).locate ((top n b).higher 19) 4 (by
    rw [show (clock n b).P=1 from rfl];cases b <;> decide +kernel)

theorem tap5 : (clock n b).tap 5=site n+17 :=
  (clock n b).locate ((top n b).higher 17) 5 (by
    rw [show (clock n b).P=1 from rfl];cases b <;> decide +kernel)

theorem literal :
    let c := clock n b
    [c.x (c.tap 1),c.x (c.tap 2),c.x (c.tap 3)]=input b := by
  dsimp only
  rw [tap1,tap2,tap3]
  change [board n b (site n+↑(23:Nat)),board n b (site n+↑(22:Nat)),
    board n b (site n+↑(20:Nat))]=_
  rw [top n b 23,top n b 22,top n b 20]
  cases b <;> decide

theorem toggle : Copy.flip (board n false) (site n+20)=board n true :=
  Retry.toggle n (j:=20) (by decide)

theorem physical (t : Nat) (i : Int) :
    (clock n b).row t i=run (board n b) t (i+↑t) := by
  change frame (board n b) (1*t) i=_
  rw [Nat.one_mul];rfl

theorem slots :
    run (board n b) 3 (site n+25)=true ∧
    run (board n b) 21 (site n+41)=(!b) ∧
    run (board n b) 21 (site n+40)=b ∧
    run (board n b) 33 (site n+52)=b ∧
    run (board n b) 57 (site n+74)=b := by
  have o := (top n b).run 3 22
  have p := (top n b).run 21 20
  have u := (top n b).run 21 19
  have v := (top n b).run 33 19
  have w := (top n b).run 57 17
  rw [frame,show site n+↑(22:Nat)+↑(3:Nat)=site n+25 by omega] at o
  rw [frame,show site n+↑(20:Nat)+↑(21:Nat)=site n+41 by omega] at p
  rw [frame,show site n+↑(19:Nat)+↑(21:Nat)=site n+40 by omega] at u
  rw [frame,show site n+↑(19:Nat)+↑(33:Nat)=site n+52 by omega] at v
  rw [frame,show site n+↑(17:Nat)+↑(57:Nat)=site n+74 by omega] at w
  rw [o,p,u,v,w]
  cases b <;> decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Resend.Drain
