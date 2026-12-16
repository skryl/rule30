import Rule30.WatchHeadCanalSoloRetryAdapter

import Rule30.WatchHeadCanalLandingClock

/-! Preserve the original clock's literal program and all rays east of
the selected threshold, including the threshold itself. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Retry
open Quick.Seven.Library
open Steer (Present)
open Packet (Has)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
open Armed (A B C D F Prefix Live Launch Following Alarm Quiet Check closed beatAt)
open Fast (Clock)
open Gate (entry port)

variable (q : Clock) (t n : Nat)

theorem aligned (r : Nat) (i : Int) (l : entry t n+37≤i) :
    Ruler.frame (board t n q.x) r i=Ruler.frame q.x r (i-37) := by
  rw [Ruler.frame,Ruler.frame,rays _ _ _ _ _ (by omega)]
  congr 1;omega

theorem fixed (d : Nat) :
    Ruler.frame (board t n q.x) (2^d) (Flare.Retry.Anchor.inspect (2^d))≠board t n q.x (Flare.Retry.Anchor.inspect (2^d)) := by
  have h := Flare.Retry.Anchor.changed (Flare.Retry.Anchor.prepared 0) d
  have e := Flare.Retry.Anchor.deep (2^d)
  have u : 0≤(↑(2^d:Nat):Int) := Int.ofNat_nonneg _
  have p := (space t n).1
  have lo (i : Int) (l : i<0) : board t n q.x i=Flare.Retry.Anchor.put 0 i := by
    rw [lower _ _ _ _ (by omega),(Flare.Retry.Anchor.prepared 0).below _ l]
  have f : Ruler.frame (board t n q.x) (2^d) (Flare.Retry.Anchor.inspect (2^d))=
      Ruler.frame (Flare.Retry.Anchor.put 0) (2^d) (Flare.Retry.Anchor.inspect (2^d)) :=
    light_cone (fun i _ _ => lo i (by omega))
  rw [f,lo _ (by omega)]
  exact h

def clock (room : entry t n≤q.d) (o : Nat) (power : q.P=2^o) : Clock where
  x := board t n q.x
  d := q.d+37
  P := q.P
  E := q.E
  H := by
    intro i hi
    rw [aligned _ _ _ _ _ (by omega),q.H _ (by omega),upper _ _ _ _ (by omega)]
  B j := (q.d+37-Flare.Retry.Anchor.inspect (2^(o+j))).toNat
  L j := by
    have h := Flare.Retry.Anchor.deep (2^(o+j))
    have p := (space t n).1
    unfold Gate.bound at p
    have u : 0≤(↑(2^(o+j):Nat):Int) := Int.ofNat_nonneg _
    rw [power,←Nat.pow_add,
      show q.d+37-↑(q.d+37-Flare.Retry.Anchor.inspect (2^(o+j))).toNat=Flare.Retry.Anchor.inspect (2^(o+j)) by
        unfold entry at room;omega]
    exact fixed q t n _

variable (room : entry t n≤q.d) (o : Nat) (power : q.P=2^o)

theorem loaded {p : CTS.Program} (h : q.Loaded p) :
    (clock q t n room o power).Loaded p := by
  apply Eq.trans _ h
  unfold Clock.table
  apply congrArg List.ofFn
  funext i
  change Ruler.frame (board t n q.x) (q.P-1) (q.d+37+1+↑i.val)=_
  rw [aligned _ _ _ _ _ (by omega)]
  congr 1;omega

theorem tap {k : Nat} (l : entry t n≤q.tap k) :
    (clock q t n room o power).tap k=q.tap k+37 := by
  apply Rightmost.unique ((clock q t n room o power).change k)
  have a := q.change k
  change Rightmost (Ruler.frame (board t n q.x) (q.P*2^k)) (board t n q.x) _
  constructor
  · rw [aligned _ _ _ _ _ (by omega),upper _ _ _ _ (by omega),Int.add_sub_cancel]
    exact a.1
  intro i hi
  rw [aligned _ _ _ _ _ (by omega),upper _ _ _ _ (by omega)]
  exact a.2 _ (by omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Retry
