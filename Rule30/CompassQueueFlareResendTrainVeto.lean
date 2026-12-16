import Rule30.CompassQueueFlareResendTrainSource
import Rule30.CompassQueueFlareRetryVeto

/-! The first head controls the second head on the physical row.
Each diagnostic removes every high-head parse at the chosen date. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Resend.Train

open Fast (Clock Top)
open Center.Reverse (word short tail crop)
open Center (word_bit)
open Port (Rest doubleLow)
open Ruler (frame)
set_option Elab.async false
variable {x : Row} {a : Int} {n i j k t u : Nat}

open Pulse (Word)
open Watched.Control.Motion.Vault (Ray.walk)

def cut (n t r : Nat) := Copy.flip (run (board n true) t) (site n+↑r)
def early (n : Nat) := cut n 27 45
def late (n : Nat) := cut n 63 80

variable (n : Nat)

theorem blocks {r : Nat} (e : (clock n true).E+t=Binary.age i [true])
    (p : (clock n true).tap (i+1)+↑t=site n+↑r) (k : Nat) (w : Word) :
    ¬Binary.parse (clock n true) 1 (fun s => cut n t r (s+↑t)) k (true::w)=true := by
  apply Binary.noHead e
  constructor
  · dsimp only
    rw [physical,cut,Copy.flip,if_pos p]
    exact fun a => (Bool.not_eq_self _).mp a
  intro s l
  rw [physical]
  dsimp only
  rw [cut,Copy.flip,if_neg (by omega)]

theorem earlyBlock (k : Nat) (w : Word) :
    ¬Binary.parse (clock n true) 1 (fun s => early n (s+27)) k (true::w)=true := by
  refine blocks n (t:=27) (i:=2) (r:=45) rfl ?_ k w
  rw [show 2+1=3 from rfl,earlyTap];omega

theorem lateBlock (k : Nat) (w : Word) :
    ¬Binary.parse (clock n true) 1 (fun s => late n (s+63)) k (true::w)=true := by
  refine blocks n (t:=63) (i:=3) (r:=80) rfl ?_ k w
  rw [show 3+1=4 from rfl,lateTap];omega

theorem feeds : run (early n) 36 (site n+80)=false := by
  have g := Retry.Tag.changed (top n true) 27 18
  rw [show site n+↑(27:Nat)+↑(18:Nat)=site n+↑(45:Nat) by omega] at g
  have v := g.run 36 17
  rw [frame,show site n+↑(27:Nat)+↑(17:Nat)+↑(36:Nat)=site n+80 by omega] at v
  exact v.trans (by decide +kernel)

theorem headChain :
    let q := clock n true
    Binary.parse q 1 (q.row 27) 2 [true]=true ∧
    (∀ d,Binary.Move q [1] (q.row 27) d ↔ d=36) ∧
    Binary.parse q 1 (q.row 63) 3 [true]=true ∧
    run q.x 27 (q.tap 3+27)=true ∧ run q.x 63 (q.tap 4+63)=true ∧
    run (early n) 36 (q.tap 4+63)=false := by
  obtain ⟨_,e,t,_,d,r⟩ := moves n 2
  rw [show launch 2=27 from rfl,show launch (2+1)=63 from rfl] at r
  rw [show t=36 by omega] at d
  refine ⟨e,d,(moves n 3).2.1,?_⟩
  dsimp only
  rw [earlyTap,lateTap,show site n+18+27=site n+45 by omega,
    show site n+17+63=site n+80 by omega]
  exact ⟨(copied n true).1,(copied n true).2,feeds n⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Resend.Train
