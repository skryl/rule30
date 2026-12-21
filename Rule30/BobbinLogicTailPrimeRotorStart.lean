import Rule30.BobbinLogicTailPrimeRotorBreak
import Rule30.BobbinLogicTailPrimeRotorWeighted

/-!
The weighted initializer has an exact periodic exterior before warmup.
A few additional rotor turns place the stationary comparison entirely
inside that exterior until the weighted port has opened.
-/
namespace Rule30.Selector.Weighted.Receiver
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Field.Write
open TwentyThree.ArrayBit.Parallel.Ripple (history)
open Field.Pair.Prime (Tile tape)
open Field.Pair.Prime.Rotor (wind entrance)

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
set_option Elab.async false

variable {x s : Tape} {n i t m : Nat}

private theorem stays (v : Stable s) (i : Nat) : reserve i s=s := by
  have e := Repeat.unpacked (stack i) s
  rw [stack,Field.cycle v] at e
  exact e

private theorem idlePrepend (w : List Tile) (v : Stable s) : Stable (tape w s) := by
  have g := Pair.Prime.Weight.waiting w s 1
  have e : stack 1=history := by rfl
  rw [show fillTrace (stack 1) s=s from Field.cycle v 1,e] at g
  have h := Repeat.unpacked history (tape w s)
  rw [g] at h
  exact h

private theorem dock : Stable (Pair.Prime.place 1 Pair.Prime.Rotor.stock) :=
  idlePrepend [1] wind

private theorem pilot : Stable (Pair.Prime.Thirty.preload (Pair.Prime.place 1 Pair.Prime.Rotor.stock)) := by
  rw [Pair.Prime.Thirty.preload,stays dock]
  exact idlePrepend _ dock

theorem stable : Stable entrance := by
  rw [entrance,Pair.Prime.Thirty.entrance,stays pilot]
  exact idlePrepend _ pilot

theorem waiting : Stable supply := by
  rw [supply,stays stable,fast,Stable,Write.passive]
  exact congrArg (Write.load true) (Field.prepend _ stable)

theorem tail : drop entrance 18844=Pair.Prime.Rotor.stock := by
  rw [entrance,Pair.Prime.Thirty.entrance,stays pilot,Pair.Prime.Thirty.preload,stays dock]
  have e : Pair.Prime.span Pair.Prime.Thirty.stem=594 := rfl
  rw [show 18844=Pair.Prime.span Pair.Prime.Thirty.stem+(Pair.Prime.span Pair.Prime.Thirty.stretch+20)
      by rw [e,Pair.Prime.Thirty.shape.1],
      Rec.split,Pair.Prime.tail,Rec.split,Pair.Prime.tail]
  exact Rec.tail _ _ _

def prewarm (w : List Nat) (a : Tape) :=
  pad (line (times w) a (reserve (base (times w)) supply))

theorem stockBefore (w : List Nat) (a : Tape) :
    drop (prewarm w a) (wall w+18844)=Pair.Prime.Rotor.stock := by
  obtain ⟨h,d⟩ := init (line (times w) a (reserve (base (times w)) supply))
  obtain ⟨f,u⟩ := Weighted.through (by decide) h d
  have v : reserve (base (times w)) supply=fast true entrance := by rw [stays waiting,supply,stays stable]
  replace u := u.trans v
  obtain ⟨_,q⟩ := run_fast (by omega) f u
  rw [Rec.split]
  have z : drop (prewarm w a) (wall w)=entrance := q
  rw [z,tail]

theorem period (d : drop x n=Pair.Prime.Rotor.stock) (e : n+2*t≤m) :
    steps x t m=steps x t (m+14) := by
  induction t generalizing m with
  | zero =>
    obtain ⟨j,a⟩ := Nat.exists_eq_add_of_le (show n≤m by omega)
    have u := congrFun (show drop Pair.Prime.Rotor.stock 14=Pair.Prime.Rotor.stock from Pair.Prime.Rotor.shifted 1) j
    rw [←d,drop,drop,drop,show n+(14+j)=m+14 by omega,a.symm] at u
    exact u.symm
  | succ t ih =>
    obtain ⟨j,h⟩ := Nat.exists_eq_add_of_le (show 2≤m by omega)
    have v : m=j+2 := by omega
    rw [v,steps,push,show j+2+14=j+14+2 by omega,push]
    rw [ih (m:=j+2) (by omega),ih (m:=j+1) (by omega),ih (m:=j) (by omega),
      show j+2+14=j+14+2 by omega,show j+1+14=j+14+1 by omega]

end Rule30.Selector.Weighted.Receiver
