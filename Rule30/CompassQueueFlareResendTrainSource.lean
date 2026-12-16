import Rule30.CompassQueueFlareResendTrainAccept

/-! Two consecutive generated heads of the one-rule Binary Queue.
Keep both positions fixed for comparison against the zero input. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Resend.Train

open Fast (Clock Top)
open Center.Reverse (word short tail crop)
open Center (word_bit)
open Port (Rest doubleLow)
open Ruler (frame)
set_option Elab.async false
variable {x : Row} {a : Int} {n i j k t u : Nat}

open Focus.Path (state)
def fuel (b : Bool) := if b then 0x1ef6c78 else 0x1cf6c78
def board (n : Nat) (b : Bool) := Rounds.install n (fuel b)
def code (n : Nat) := Rounds.code n (fun w => fuel (w.head?.getD false))

variable (n : Nat) (b : Bool)

theorem placed : (code n).row [b]=board n b := Rounds.encoded ..

theorem top : Top (board n b) (site n) (fuel b) := Rounds.initial n _

theorem ready : Armed (board n b) (site n) :=
  Rounds.armed n (by cases b <;> decide)

theorem rest : Rest (board n b) (site n) :=
  ⟨(ready n b).1,(Rounds.packed (top n b) _).trans (by cases b <;> decide)⟩

def clock := Rounds.clock n (fuel b) 0 24 (Binary.age 0 [b])
  ((top n b).returns (k:=24) (by cases b <;> decide))

theorem loaded : Binary.Loaded (clock n b) program := by
  have h : (List.ofFn fun i : Fin (Fast.raw program).length =>
      (fuel b).testBit (24+i.val))=Fast.raw program := by cases b <;> decide +kernel
  apply Eq.trans _ h
  change (List.ofFn fun i : Fin (Fast.raw program).length =>
    board n b (site n+↑(24:Nat)+↑i.val))=_
  congr 1
  funext i
  rw [show site n+↑(24:Nat)+↑i.val=site n+↑(24+i.val:Nat) by omega,top n b (24+i.val)]

theorem initialTap : (clock n b).tap 1=site n+21 :=
  (clock n b).locate ((top n b).higher 21) 1 (by
    rw [show (clock n b).P=1 from rfl];cases b <;> decide)

theorem literal : board n b ((clock n b).tap 1)=b := by
  rw [initialTap,show site n+21=site n+↑(21:Nat) from rfl,top n b 21]
  cases b <;> decide

theorem toggle : Copy.flip (board n true) (site n+21)=board n false :=
  Retry.toggle n (j:=21) (by decide)

theorem earlyTap : (clock n true).tap 3=site n+18 :=
  (clock n true).locate ((top n true).higher 18) 3 (by
    rw [show (clock n true).P=1 from rfl];decide +kernel)

theorem lateTap : (clock n true).tap 4=site n+17 :=
  (clock n true).locate ((top n true).higher 17) 4 (by
    rw [show (clock n true).P=1 from rfl];decide +kernel)

theorem copied :
    run (board n b) 27 (site n+45)=b ∧ run (board n b) 63 (site n+80)=b := by
  have u := (top n b).run 27 18
  have v := (top n b).run 63 17
  rw [frame,show site n+↑(18:Nat)+↑(27:Nat)=site n+45 by omega] at u
  rw [frame,show site n+↑(17:Nat)+↑(63:Nat)=site n+80 by omega] at v
  rw [u,v]
  cases b <;> decide +kernel

def launch (i : Nat) := Binary.elapsed program [true] i

theorem schedule (i : Nat) : launch i=2^i*9-9 := by rw [launch,Binary.elapsed,steady];rfl

theorem moves (i : Nat) :
    let q := clock n true
    Binary.State q (state program [true] i) (launch i) ∧
    Binary.parse q 1 (q.row (launch i)) i [true]=true ∧
    ∃ t,0<t ∧ (∀ d,Binary.Move q [1] (q.row (launch i)) d ↔ d=t) ∧
      launch i+t=launch (i+1) := by
  obtain ⟨v,r,t,l,d,e,_⟩ := Binary.move (loaded n true) rfl (live (i+1))
  rw [steady] at r
  exact ⟨v,r,t,l,d,e⟩

theorem physical (t : Nat) (i : Int) :
    (clock n b).row t i=run (board n b) t (i+↑t) := by
  change frame (board n b) (1*t) i=_
  rw [Nat.one_mul];rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Resend.Train
