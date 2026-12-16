import Rule30.CouplerFreshMask
import Rule30.CouplerFreshSocket
import Rule30.CouplerArchiveBand
import Rule30.MovingReelMarchPackRun

/-! Age discrimination writes its answer as the new Duo input.
The same western program can re-encode both answers as active
Triple records and keep them indefinitely. -/
namespace Rule30.Coupler.Fresh
open Center.Reverse (word)
open MovingReel.March
open ForwardLoom.Braid (view view_run)
open Echo (Has West Segment Runs route)
open Duo (live)
open Triple (passes)
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000
set_option Elab.async false

variable {x y z p q : Row} {i j : Int} {w m n k r s t u : Nat} {a b c d e f v h : Bool}
open Archive (frame Ready alive TraceAt retained horizon)
open Archive.Socket (Shared mount warm started span fork)
open Quick.Seven.Library.Steer.Back (repair)

open Archive.Pickup (Belt turn)
open Archive (budget distinct inside advanceBy)

def input (x z : Row) (n t : Nat) (c d : Bool) (p : Row) :=
  warm x (reader c d p z t) n

def dock (x : Row) (n t : Nat) := view (run x (span n+(t+78))) (-60)

theorem earlier (x z p : Row) (n t : Nat) (c d : Bool) (l : k≤Archive.Socket.count n) (g : 0≤i) :
    run (input x z n t c d p) (26*k) (position k-Archive.Socket.loc n+i)=station x k i :=
  Archive.Socket.earlier _ _ l g

theorem continuous (h : Shared z (frame x n) t) (l : u≤t) (g : -1≤i) :
    run (input x z n t c d p) (span n+u) i=run (frame x n) u i := by
  rw [input,reader,run_add,(started ..).1,openEast h l (by omega)]

theorem loaded (h : Shared z (frame x n) t) :
    let y := dock (input x z n t c d p) n t
    West y p ∧ Has y (live (first c d (TraceAt x n (-1) t)) (second c d)) := by
  dsimp only [dock,input]
  rw [run_add,(started ..).1]
  exact rewrite h

theorem apart (h : fork x r s t) :
    first c d (TraceAt x r (-1) t) ≠ first c d (TraceAt x s (-1) t) := by
  exact (show ∀a b c d : Bool,a≠b → first c d a≠first c d b by decide) _ _ _ _ h.2

theorem common (h : ∀j<↑w,frame x r j=frame x s j) :
    ∀j<↑w,run (input x z r t c d p) (span r) j=run (input x z s t c d p) (span s) j := by
  intro j l
  rw [input,input,(started ..).1,(started ..).1,mount,mount,h _ l]

def installX (c d e : Bool) (z : Row) (t : Nat) :=
  reader c d (Pack.write e (Drive.field Triple.loop)) z t

def mark (y : Row) (t : Nat) := view (run y (t+241)) (-162)

theorem store (h : Shared z y t) :
    Belt (mark (mount (installX c d e z t) y) t) e (!(second c d))
      (!(first c d (run y t (-1)))) := by
  have r := rewrite (c:=c) (d:=d) (p:=Pack.write e (Drive.field Triple.loop)) h
  have l := Pack.append r.1 r.2
  have eq (u : Row) : Pack.loaded (view (run u (t+78)) (-60))=mark u t := by
    funext j
    rw [Pack.loaded,view,view_run,view,←run_add,mark,view]
    congr 1 <;> omega
  rw [eq] at l
  exact l

def atAge (x : Row) (n : Nat) := station x (2*n)

theorem kept (h : Belt x a b c) (n : Nat) : Belt (atAge x n) a b c := by
  have w : West x (route (passes (2*n)) (Drive.field Triple.loop)) := by
    rw [←Triple.fixed];exact h.1
  have f := Triple.hold a b c n w h.2
  rw [passes,List.length_replicate] at f
  exact f

theorem returned (h : Shared z (frame x n) t) (u : Nat) :
    let y := warm x (installX c d e z t) n
    Belt (atAge (view (run y (span n+(t+241))) (-162)) u) e (!(second c d))
      (!(first c d (TraceAt x n (-1) t))) := by
  dsimp only
  rw [run_add,(started ..).1]
  exact kept (store h) _

theorem deep (h : Ready x a b f) (k w : Nat) (p : Row) (c d : Bool) :
    ∃r s t,k≤r ∧ r<s ∧ s≤k+11*2^w ∧ r%11=s%11 ∧
      w<t ∧ t≤horizon (-1) (s-r) ∧
      let z := frame x r
      let i := input x z r t c d p
      let j := input x z s t c d p
      (∀v<↑w,run i (span r) v=run j (span s) v) ∧
      (∀u<t,run i (span r+u) (-1)=run j (span s+u) (-1)) ∧
      ∃a b,a≠b ∧
        West (dock i r t) p ∧ Has (dock i r t) (live a (second c d)) ∧
        West (dock j s t) p ∧ Has (dock j s t) (live b (second c d)) := by
  obtain ⟨r,s,t,l,m,o,g,e,lt,ht,z⟩ := Archive.Socket.distant h k w
  have y := Archive.Socket.self (frame x r) t
  refine ⟨r,s,t,l,m,o,g,lt,ht,common e,?_,_,_,apart z,
    (loaded y).1,(loaded y).2,loaded z.1⟩
  intro u v
  rw [continuous y (by omega) (by decide),continuous z.1 (by omega) (by decide),z.1.2 u v]

end Rule30.Coupler.Fresh
