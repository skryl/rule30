import Rule30.LampStopBankRepeat

/-!
A finite request strip precedes the repeated response circuit.
The same unedited row supplies the first request and all later
ones. The finite prefix and the fixed response program are chosen
before the periodic exteriors. Different programs need not share
an exterior.
-/
namespace Rule30.LampStop.Bank.Loop
open TrackSpool.Quad (Q)
open TrackSpool.Duo (Action)
open Grid.Revisit.PhaseCounter
open Wheel (At Feed)
open HiddenTile.Fir (view)
open DoubleRelay.Bobbin Track
set_option Elab.async false
set_option maxHeartbeats 2300000

def supply (u v : List Action) : Feed := fun i =>
  if h : i<(orders u).length then (orders u)[i] else feed v (i-(orders u).length)
def start (x : Row) (l : Nat) := view (run x (stamp l)) (-(7480*↑l))

theorem prefixFits (u v : List Action) : Fits (supply u v) 0 (orders u) := by
  intro i h
  rw [Nat.zero_add,supply,dif_pos h]

theorem suffix (u v : List Action) (k : Nat) :
    supply u v ((orders u).length+k)=feed v (0+k) := by
  rw [supply,dif_neg (by omega),Nat.add_sub_cancel_left,Nat.zero_add]

theorem stockPeriod (u v : List Action) :
    Wheel.Repeats (supply u v) (orders u).length (slots v) := by
  refine ⟨(periodic v).1,?_⟩
  intro i l
  rw [supply,supply,dif_neg (by omega),dif_neg (by omega),
    show i+slots v-(orders u).length=i-(orders u).length+slots v by omega,
    (periodic v).2 _ (by omega)]

variable {x : Row} {u v : List Action} {p b : Bool} {j : Int} {s : Fin 4}

theorem relocate (h : At x (supply u v) (orders u).length j s) :
    At (view x j) (feed v) 0 0 s := by
  refine ⟨⟨?_,?_,h.1.2.2⟩,?_⟩
  · intro k l
    have q := Sentry.viewBorder (h.1.1 k l) j
    rw [Int.sub_self] at q
    exact q
  · have q := Sentry.viewStrip h.1.2.1 j
    rw [Int.sub_self] at q
    exact q
  intro i l
  have a := Wheel.sameStock (c:= -j) (suffix u v) (show j+i<j by omega)
  rw [show j+ -j=0 by omega,show j+i+ -j=i by omega] at a
  rw [view,h.2 _ (by omega),a]

theorem boot (h : At x (supply u v) 0 0 (pack (seed b))) (d : scan (seed b) u=seed p) :
    Frame (start x u.length) v 0 p := by
  have a := take (prefixFits u v) h
  rw [act,d,Nat.zero_add,Int.zero_sub] at a
  have z := relocate a
  rw [count,←Nat.mul_assoc,Int.natCast_mul,←Int.mul_assoc] at z
  rw [Frame,location,index,Nat.mul_zero,Int.natCast_zero,Int.mul_zero,Int.neg_zero]
  exact z

theorem install (u v : List Action) :
    ∃e : Encoding,∀b p,scan (seed b) u=seed p →
      Frame (start (e.row (input b)) u.length) v 0 p := by
  obtain ⟨e,g⟩ := (stockPeriod u v).encoded
  refine ⟨e,?_⟩
  intro b p d
  have t := g (input b) 0
  rw [Nat.mul_zero,run,Wheel.state,show Wheel.input (input b)=pack (seed b) by cases b <;> rfl] at t
  exact boot t d

theorem rawInput (x : Row) (l : Nat) (v : List Action) (n : Nat) :
    read (start x l) v n=run x (stamp l+tick v n) (-(7480*↑l)+site v n) := by
  rw [read,start,HiddenTile.Fir.view_run,view,←run_add]

variable {α : Type} (c : Controller α) {w : List α}

theorem generated (e : Ready c w) (d : Track.kind c w=.broadcast) :
    ∃a : Encoding,Frame (start (a.row (input false)) w.length) (second c w) 0 (w.any c.flag) := by
  obtain ⟨a,z⟩ := install (first c w) (second c w)
  rw [firstSize] at z
  exact ⟨a,z false _ (select c e d)⟩

variable (ne : ∀x b,c.kind x≠.halt → c.output b x≠[])
include ne

theorem runAgain (e : Ready c w) (d : Track.kind c w=.broadcast) :
    ∃a : Encoding,
    let x := start (a.row (input false)) w.length
    let v := second c w
    read x v 0=w.any c.flag ∧
    ∀n,answer x v n=response c w (read x v n) ∧
      (answer x v n).hi=read x v (n+1) ∧
      (∀i,changed x v n i≠run x (tick v n) i ↔ i=site v n) ∧
      ∀k,future x v n k=state v (!(read x v n)) (k+1) := by
  obtain ⟨a,h⟩ := generated c e d
  refine ⟨a,(repeated h 0).1,?_⟩
  intro n
  obtain ⟨r,g,t⟩ := repeated h n
  refine ⟨?_,t,only _ _ _,consequence h n⟩
  dsimp only
  rw [r,g]
  exact follow c ne (fun y u => (e.2.1 y u).trans d) _ true false

end Rule30.LampStop.Bank.Loop
