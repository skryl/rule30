import Rule30.WatchHeadCanalSoloEdgeRack

/-! Keep the fixed header and physical fast-clock rays in a rack
of arbitrary finite width. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Edge
open Quick.Seven.Library
open Steer (Present)
open Packet (Has)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
open Armed (A B C D F Prefix Live Launch Following Alarm Quiet Check closed beatAt)
open Plan.Packed (join pack pack_bit pack_lt ones)
open Packet (evolve)
open Wait (rawStep roll socket bridge Waiting Miss Returns visit)
open Packet (agree)
namespace Rack

open Fast (Clock)
open Gate (entry port)

variable (a : Rack) (q : Clock) (t n : Nat)

theorem aligned (r : Nat) (i : Int) (l : entry t n+↑a.d≤i) :
    Ruler.frame (a.board t n q.x) r i=Ruler.frame q.x r (i-↑a.d) := by
  rw [Ruler.frame,Ruler.frame,a.rays _ _ _ _ _ (by omega)]
  congr 1;omega

theorem fixed (d : Nat) :
    Ruler.frame (a.board t n q.x) (2^d) (Flare.Retry.Anchor.inspect (2^d))≠a.board t n q.x (Flare.Retry.Anchor.inspect (2^d)) := by
  have h := Flare.Retry.Anchor.changed (Flare.Retry.Anchor.prepared 0) d
  have e := Flare.Retry.Anchor.deep (2^d)
  have u : 0≤(↑(2^d:Nat):Int) := Int.ofNat_nonneg _
  have p := (Retry.space t n).1
  have lo (i : Int) (l : i<0) : a.board t n q.x i=Flare.Retry.Anchor.put 0 i := by
    rw [a.lower _ _ _ _ (by omega),(Flare.Retry.Anchor.prepared 0).below _ l]
  have f : Ruler.frame (a.board t n q.x) (2^d) (Flare.Retry.Anchor.inspect (2^d))=
      Ruler.frame (Flare.Retry.Anchor.put 0) (2^d) (Flare.Retry.Anchor.inspect (2^d)) :=
    light_cone (fun i _ _ => lo i (by omega))
  rw [f,lo _ (by omega)]
  exact h

def clock (room : entry t n≤q.d) (o : Nat) (power : q.P=2^o) : Clock where
  x := a.board t n q.x
  d := q.d+↑a.d
  P := q.P
  E := q.E
  H := by
    intro i hi
    rw [a.aligned _ _ _ _ _ (by omega),q.H _ (by omega),a.upper _ _ _ _ (by omega)]
  B j := (q.d+↑a.d-Flare.Retry.Anchor.inspect (2^(o+j))).toNat
  L j := by
    have h := Flare.Retry.Anchor.deep (2^(o+j))
    have p := (Retry.space t n).1
    unfold Gate.bound at p
    have u : 0≤(↑(2^(o+j):Nat):Int) := Int.ofNat_nonneg _
    rw [power,←Nat.pow_add,
      show q.d+↑a.d-↑(q.d+↑a.d-Flare.Retry.Anchor.inspect (2^(o+j))).toNat=Flare.Retry.Anchor.inspect (2^(o+j)) by
        unfold entry at room;omega]
    exact a.fixed q t n _

variable (room : entry t n≤q.d) (o : Nat) (power : q.P=2^o)

theorem loaded {p : CTS.Program} (h : q.Loaded p) :
    (a.clock q t n room o power).Loaded p := by
  apply Eq.trans _ h
  unfold Clock.table
  apply congrArg List.ofFn
  funext i
  change Ruler.frame (a.board t n q.x) (q.P-1) (q.d+↑a.d+1+↑i.val)=_
  rw [a.aligned _ _ _ _ _ (by omega)]
  congr 1;omega

theorem tap {k : Nat} (l : entry t n≤q.tap k) :
    (a.clock q t n room o power).tap k=q.tap k+↑a.d := by
  apply Rightmost.unique ((a.clock q t n room o power).change k)
  have obs := q.change k
  change Rightmost (Ruler.frame (a.board t n q.x) (q.P*2^k)) (a.board t n q.x) _
  constructor
  · rw [a.aligned _ _ _ _ _ (by omega),a.upper _ _ _ _ (by omega),Int.add_sub_cancel]
    exact obs.1
  intro i hi
  rw [a.aligned _ _ _ _ _ (by omega),a.upper _ _ _ _ (by omega)]
  exact obs.2 _ (by omega)

end Rack
end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Edge
