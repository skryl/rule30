import Rule30.CopperBellowsRelay
import Rule30.DoubleRelayBobbinTrackOriginLatch

/-! Every terminal return of the actual compiled counter program is strictly after the receiver's first report. Even the earliest cycle therefore admits an unmasked listener. -/
namespace Rule30.Copper.Bellows
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal hiding extra
open Pulse (Word)
open Ruler (frame)
open Track.Latch.Pair (payload)
open GuardFork (Socket)
open Chant (program)
open Track (Lane Sym)
open Track.Mirror (X Y Letter extra)
open Track.Latch.Script (alphabet controller)
open Track.Latch.Silence (front_pick selected_at)
open Track (Triple High)

set_option Elab.async false
set_option maxRecDepth 6200

open Track.Latch (seed)
open Track.Mirror (tape)

theorem small (P : Word) (i : Nat) :
    (iterateSource CTS.next (seed P) i).tape.length≤48 := by
  have h := Track.Origin.count_bound (iterateSource CTS.next (seed P) i) (40-i%40)
  have p : i+(40-i%40)=40*(i/40+1) := by omega
  rw [←Code.plus,p,Track.Latch.cycle,show (seed P).tape.length=8 from rfl] at h
  omega

theorem order {P : Word} {s : CTS.Config (program P)} {j k : Nat}
    (e : iterateSource CTS.next s j=seed P)
    (w : 48<(iterateSource CTS.next s k).tape.length) : k<j := by
  apply Nat.lt_of_not_ge
  intro h
  rw [show k=j+(k-j) by omega,Code.plus,e] at w
  exact Nat.not_lt_of_ge (small P _) w

private theorem large (a b : Nat) : 48<Forte.length a b := by
  have z : 2≤Verse.atY := by decide +kernel
  unfold Forte.length Forte.extent Forte.cursor Forte.number Verse.index
  omega

def terminal (x y j : Nat) := iterateSource CTS.next (Scale.initial x y) j=seed Verse.P
def time (x y : Nat) := (Forte.rig x y).time (tape x y)
def date (x y : Nat) := Chant.due (Forte.rig x y)

variable {x y j : Nat}

theorem later (e : terminal x y j) : (Forte.rig x y).command+7<j := by
  apply order (P:=Verse.P) e
  exact Nat.lt_of_lt_of_eq (large _ _) (Forte.joint x y).2.composing.now.symm

theorem delivered (e : terminal x y j) : date x y+1<time x y j := by
  let q := Forte.rig x y
  have z := (Forte.joint x y).2.before
  rcases Nat.eq_or_lt_of_le (show q.command+7+1≤j from later e) with h|h
  · rw [←h]
    exact z
  exact Nat.lt_trans z (q.earlier _ (Forte.liveAll x y j) h)

end Rule30.Copper.Bellows
