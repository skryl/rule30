import Rule30.TrackSpoolQuotientFieldCause

/-!
A single intervention at a generated survivor reaches every ray of
the unbounded field, infinitely often. These clocks are the common
reset visits, depending only on width and address. They are a subset
of visits, not a claim that the two runs have identical tap positions.
-/
namespace Rule30.TrackSpool.Quotient.Field.Divide
open Grid.Revisit.PhaseCounter.Wheel.Hold (Held stored)
open Link (Cell)
open Ruler (frame)

def reach (n d : Nat) := 1224*n+298+d
def sampleAge (n d m : Nat) :=
  wait d signal+Pulse.delay (305+age n) (reach n d)*m
def date (n d m : Nat) := age n+sampleAge n d m
def location (n d m : Nat) := site n d+↑(date n d m)

private theorem repeatAt {x : Row} {c : Nat} (h : Pulse.Blank x c) (t u m : Nat)
    (j : Int) (l : -(u:Int)≤j) :
    frame x (t+Pulse.delay c u*m) j=frame x t j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,←Nat.add_assoc]
    exact (Pulse.periodic h _ u j l).trans ih

theorem spreads {x : Row} {n : Nat} {b : Bool}
    (h : Held x (exit n) (mark b)) (e : Pulse.Blank x (305+age n:Nat)) (d m : Nat) :
    run x (sampleAge n d m) (location n d m)=b := by
  have t : frame x (wait d signal) (exit n-1-↑d)=b := by
    have k := (ray (stored h (d/2388)) _ (inside d)).1
    rw [frame,←run_add] at k
    rw [frame,wait,show exit n-1-↑d+↑(1776*(d/2388)+signal (index d):Nat)=
      exit n-612*↑(d/2388:Nat)-2388+↑(index d)+↑(signal (index d)) by unfold index;omega]
    exact k
  have f : frame x (sampleAge n d m) (exit n-1-↑d)=b := by
    rw [sampleAge,repeatAt e _ _ _ _ (by unfold reach exit;omega)]
    exact t
  rw [frame,show exit n-1-↑d+↑(sampleAge n d m)=location n d m by
    unfold location date site exit age span;omega] at f
  exact f

theorem eastward {x : Row} {k : Nat} (e : Pulse.Blank x (k:Nat)) (t : Nat) :
    Pulse.Blank (run x t) (k+t:Nat) := by
  intro r l
  have a := Pulse.front e t (r-↑t) (by omega)
  rwa [Pulse.cell,Int.sub_add_cancel] at a

variable {w : Tape} {u v : List Cell}

theorem empty (w : Tape) : Pulse.Blank (program w) 305 :=
  fun r l => (outside 0 (Link.script w)).2 r (by omega)

theorem changed (w : Tape) (i : Nat) :
    Pulse.Blank (edited w i) (305+Link.tickAt w.length i:Nat) := by
  intro r l
  have e : trial w i (Link.tickAt w.length i) r=run (program w) (Link.tickAt w.length i) r :=
    Classical.byContradiction (fun f => (show r≠cut w.length i-4 by unfold cut;omega) ((only w i r).mp f))
  rw [trial,if_neg (by omega),Nat.sub_self,run] at e
  exact e.trans (eastward (empty w) _ _ l)

theorem signalAt (w : Tape) (d m : Nat) :
    let n := Link.slots w.length
    run (program w) (date n d m) (location n d m)=flag w := by
  have h := begin 0 (Link.script w)
  rw [Link.size,computed] at h
  dsimp only
  rw [date,run_add]
  exact spreads h (eastward (empty w) _) d m

theorem Live.propagates (h : Live w u v) (d m : Nat) :
    let n := Link.slots w.length
    trial w u.length (date n d m) (location n d m)=true := by
  have a := h.prompt
  let n := Link.slots w.length
  let t := Link.tickAt w.length u.length
  have e := eastward (changed w u.length) (age n-t)
  rw [show 305+Link.tickAt w.length u.length+(age n-t)=305+age n by
    unfold t n;omega] at e
  change trial w u.length (date n d m) _=true
  rw [trial,if_neg (by unfold date n;omega),date,
    show age n+sampleAge n d m-Link.tickAt w.length u.length=age n-t+sampleAge n d m by
      unfold t n;omega,run_add]
  exact spreads h.launch e d m

theorem cause (h : Live w u v) :
    let t := Link.tickAt w.length u.length
    let j := cut w.length u.length-4
    let z := trial w u.length
    let n := Link.slots w.length
    run (program w) t j=true ∧
    (∀r,z t r≠run (program w) t r ↔ r=j) ∧
    run (program w) (t+7104) (j-2448)=true ∧ z (t+7104) (j-2448)=false ∧
    ∀d m,run (program w) (date n d m) (location n d m)=false ∧
      z (date n d m) (location n d m)=true := by
  obtain ⟨s,c,a⟩ := h.normal
  refine ⟨s,only w _,c,a,fun d m => ⟨?_,h.propagates d m⟩⟩
  rw [signalAt,flag,(Link.normal w).mp (live.mp h).active.2.1]
  rfl

end Rule30.TrackSpool.Quotient.Field.Divide
