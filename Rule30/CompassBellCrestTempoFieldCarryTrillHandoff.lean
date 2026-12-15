import Rule30.CompassBellCrestTempoFieldCarryTrillBreak

/-! Transfer the observer from site −8720 to site 8081. The final sample precedes the restart by more than the travel time at speed one. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Trill
open Pulse (Word)
open Recur
open Choral
open Lilt (pulse)
open Rule30.HiddenTile
open Two.Feedback.Five
open Fir (view)
open Ruler (frame)


def transfer (r : Nat → Row) (b u : Nat) :=
  finalBreak r b ∧
    ((differs r (b-3) ∧ u=b+168036) ∨ (¬differs r (b-3) ∧ u=b+167995))

def hears (r : Nat → Row) (u : Nat) := ∃b,transfer r b u
def restart (n : Nat) := Recur.anchor n+168043

variable {r q : Nat → Row} {n b u : Nat} {s : Bool}

theorem causal (h : transfer r b u) : b+period+303+16801≤u := by
  unfold period
  rcases h.2 with ⟨_,p⟩|⟨_,p⟩ <;> omega

theorem heard (h : Covered r n s) (u : Nat) : hears r u ↔ u=restart n := by
  have l : 3≤endLag s := by cases s <;> decide
  have a : differs r (Recur.anchor n+endLag s-3) ↔ s=false := by
    rw [Nat.add_sub_assoc l,h.wave]
    exact (peak _).2
  unfold hears transfer
  simp only [h.final,exists_eq_left,a]
  cases s
  · simp only [not_true_eq_false,false_and,true_and,or_false,show endLag false=7 by rfl,Nat.add_assoc,restart]
  simp only [Bool.true_eq_false,false_and,not_false_eq_true,true_and,false_or,show endLag true=48 by rfl,Nat.add_assoc,restart]

theorem inputRun (w : Word) :
    Covered (run ((Coda.code 1).row w)) (Coda.last w 1) (tail w) := by
  rw [Coda.launch,tail,Chime.current,seq,Duet.menu]
  exact regular _ _

theorem trialRun {w : Word} {k : Nat} (l : k<Coda.last w 1) (e f : Bool) :
    Covered (Tap.trace ((Coda.code 1).row w) k e f) (Coda.last w 1) (Recur.flip (tail w) e f) := by
  rw [Coda.launch,tail,Chime.current,seq,Duet.menu]
  exact modified _ _ _ l

def track (r : Nat → Row) (u : Nat) : Nat → Cursor
  | 0 => ⟨8081,0⟩
  | t+1 => advance (track r u t) (r (u+t))

def inspect (r : Nat → Row) (u t : Nat) := view (r (u+t)) (track r u t).site
def flag (r : Nat → Row) (u t : Nat) :=
  (track r u t).pending=0 ∧ launchAt (inspect r u t)=true

def shift (c : Cursor) : Cursor := ⟨-8697+c.site,c.pending⟩
def Service (r : Nat → Row) (n : Nat) (x : Row) :=
  ∀t,run x t=view (r (Recur.anchor n+t)) (-8697)

variable {x : Row}

theorem scaled (x : Row) (i : Int) :
    view (view x (-8697)) i=view x (-8697+i) := by
  funext j
  simp only [view,Int.add_assoc]

theorem advanceEq (x : Row) (c : Cursor) :
    advance (shift c) x=shift (advance c (view x (-8697))) := by
  simp only [advance,shift,scaled]
  split
  · simp only [Int.add_assoc]
  split
  · simp only [Int.add_assoc]
  rfl

theorem translated (h : Service r n x) (a : Oak.Last x s) (t : Nat) :
    track r (restart n) t=shift (follow x (30*5600+t)) := by
  induction t with
  | zero =>
    rw [path a 5600 (by decide)]
    rfl
  | succ t ih =>
    rw [track,ih,advanceEq,←Nat.add_assoc,follow,h,
      show Recur.anchor n+(43+(30*5600+t))=restart n+t by unfold restart;omega]

theorem panel (h : Service r n x) (a : Oak.Last x s) (t : Nat) :
    inspect r (restart n) t=point x (30*5600+t) := by
  rw [inspect,translated h a,point,h,scaled,
    show Recur.anchor n+(43+(30*5600+t))=restart n+t by unfold restart;omega]
  rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Trill
