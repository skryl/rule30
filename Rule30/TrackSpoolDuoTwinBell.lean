import Rule30.TrackSpoolDuoTwin
import Rule30.TrackSpoolDuoJoint

/-! Stop at exactly one two-counter instruction. On decrement
the western register uses its generated seam report. On increment
the controller's next state is already fixed by the first label.
Both devices receive the same input. Neither consumes the other's
output. -/
namespace Rule30.TrackSpool.Duo.Twins
open DoubleRelay.Bobbin Track
open Weave.Counter (Program)
open LampStop
open HiddenTile.Register (detector)
set_option Elab.async false
set_option maxHeartbeats 400000

variable {n : Nat} (p : Program (Fin n)) (s : Two.Config (Fin n))

def alarm (w : List (Twin.Cell (Fin n))) (q : Quad.Q) :=
  let c := Twin.controller p
  let f := Bank.testHead c w q
  match w with
  | [] => true
  | x::_ => if c.kind x=Track.Kind.localStep then decide (c.kind (Bank.nextHead c x q.lo)=Track.Kind.halt) else f

def anchor (m : Nat) := Joint.anchor (Twin.symbols n) (Twin.controller p) m
def row (w : List (Twin.Cell (Fin n))) : Row := fun i =>
  if i<Bank.seam w.length then
    Bank.board Bank.zero (Bank.both (Twin.controller p) w) (alarm p w) i
  else board (Twin.symbols n) (Twin.controller p) (anchor p w.length) (frame w) i

def tape (w : List (Twin.Cell (Fin n))) :=
  visible p (row p w) (anchor p w.length) (frame w).length

variable {w : List (Twin.Cell (Fin n))}

theorem west (w : List (Twin.Cell (Fin n))) :
    ∀i<Bank.seam w.length,
      row p w i=Bank.board Bank.zero (Bank.both (Twin.controller p) w) (alarm p w) i := by
  intro i h
  rw [row,if_pos h]

theorem east (w : List (Twin.Cell (Fin n))) :
    Installed p (row p w) (anchor p w.length) w := by
  intro i h
  rw [row,if_neg]
  rw [Joint.count] at h
  unfold anchor Joint.anchor at h
  dsimp only at h
  omega

theorem exterior (w : List (Twin.Cell (Fin n))) :
    (∃j,HiddenTile.Restart.Past (row p w) j) ∧
    ∀i,anchor p w.length<i → row p w i=Pulse.base 0 i := by
  let m := (Bank.both (Twin.controller p) w).length
  have g := (Bank.fixed Bank.zero (Bank.both (Twin.controller p) w) (alarm p w)).1
  have d : Duo.Installed _ _ _ _ _ := east p w
  constructor
  · refine ⟨min (Bank.seam w.length) (Grid.Revisit.PhaseCounter.Wheel.limit
      (Bank.time m) (Bank.width m)),?_⟩
    intro i h
    exact (west p w i (by omega)).trans (g i (by unfold m at h;omega))
  intro i h
  rw [d.front i h,Pulse.base,Pulse.base]
  apply decide_eq_decide.mpr
  unfold anchor Joint.anchor
  dsimp only
  omega

theorem down (e : Twin.Holds s w) (h : Twin.mode (p s.pc)=.prefix) :
    ∀i<Bank.seam w.length,row p w i=Bank.code (Twin.controller p) w i := by
  have f : alarm p w=Bank.testHead (Twin.controller p) w := by
    funext q
    have k := (kind p s e).trans h
    cases w with
    | nil => contradiction
    | cons x w =>
      rw [alarm,if_neg]
      exact fun d => (show Track.Kind.prefix≠.localStep by decide) (k.symm.trans d)
  intro i l
  rw [west p w i l,f]
  rfl

theorem up (e : Twin.Holds s w) (h : Twin.mode (p s.pc)=.localStep) (t : Nat) :
    detector.fires (run (row p w) t) ↔
      t=Bank.date (2*w.length) ∧ Two.stopped p (Two.step p s) := by
  let c := Twin.controller p
  have d := Bank.openFires (x:=row p w) Bank.zero (Bank.both c w) (alarm p w)
    (by rw [Bank.short];exact west p w) t
  rw [Bank.short] at d
  have a := (kind p s e).trans h
  have l : ¬Two.stopped p s := fun q =>
    (show Track.Kind.localStep≠.halt by decide) (a.symm.trans ((terminal p s e).mpr q))
  have b := (Twin.instruction p s w e l).1
  rw [Twin.advance,a,if_neg (by decide)] at b
  rw [d,←terminal p (Two.step p s) b]
  have g : Ready c w := (Twin.simulation p s w e).1 0 (Twin.occupied e)
  obtain ⟨y,v,rfl⟩ := List.exists_cons_of_ne_nil g.1
  have z := Track.initial g.1
  obtain ⟨u,r⟩ := Bank.next c (Twin.nonempty p) z g (by
    change Track.kind (Twin.controller p) (y::v)≠.halt
    rw [a];decide)
  change c.kind y=.localStep at a
  rw [Bank.flags c (Twin.symbols n) z g,alarm,if_pos a,decide_eq_true_eq]
  change _ ↔ _ ∧ Track.kind c (Track.step c (y::v))=.halt
  rw [r]
  rfl

end Rule30.TrackSpool.Duo.Twins
