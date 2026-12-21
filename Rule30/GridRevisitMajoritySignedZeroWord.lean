import Rule30.GridRevisitMajorityHigherShiftBoard
import Rule30.GridRevisitMajorityHigherShiftWordDock
import Rule30.GridRevisitMajoritySignedZeroLayout

/-!
The signed result joins the same moving failure scan. The first
failure can occur at the signed comparison or at any subsequent
digit. Every actual failure contributes to the stationary OR.
-/
namespace Rule30.Grid.Revisit.Majority.Signed.Zero.Word
open RingScan (Tape)
open Higher.Shift.Word
open LampStop.Borrow.Script (Job)
open HiddenTile.Register (detector)
open Higher.Lever.Sweep.Patch (Break)
set_option maxHeartbeats 1200000
set_option Elab.async false

def time (p : List Op) := Script.date p.length
def center (p : List Op) (r : Nat) (w : List Bool) (v : List Job) :=
  origin (time p) r w v-1
def board (p : List Op) (r : Nat) (w : List Bool) (v : List Job) (a : Input) :=
  Layout.board p a (Higher.Shift.Word.stock (time p) r w v) (center p r w v)
def launch (p : List Op) (r : Nat) (w : List Bool) (v : List Job) (a : Input) :=
  run (board p r w v a) (time p)
def positive (p : List Op) (a : Input) := decide (0<Layout.total p a)

variable {p : List Op} {r : Nat} {w u : List Bool} {v : List Job} {a : Input}

theorem issued (d : Safe p a 0) (r : Nat) (w : List Bool) (v : List Job) :
    Contact (launch p r w v a) (center p r w v-1) (positive p a)
      (Higher.Shift.Word.stock (time p) r w v) :=
  Layout.first d _ _

theorem installed (d : Safe p a 0) (r : Nat) (w : List Bool) (v : List Job) :
    Installed (board p r w v a) (positive p a) (time p) r w v := by
  have z := issued d r w v
  have h : Route (launch p r w v a) (center p r w v-1+2) (positive p a) r w (jobs (time p) r w v) := by
    refine ⟨z.breaks,?_⟩
    rw [show center p r w v-1+2-1=center p r w v-1+1 by omega]
    exact z.motion
  rw [center,show origin (time p) r w v-1-1+2=origin (time p) r w v by omega] at h
  exact h

theorem raw (p : List Op) (r : Nat) (w : List Bool) (v : List Job) (a : Input) (j : Fin p.length) :
    board p r w v a (Layout.pin p (center p r w v) j)=a j := Layout.input _ _ _ _ _

theorem common (p : List Op) (r : Nat) (w : List Bool) (v : List Job) (a b : Input) (i : Int)
    (l : ∀j,i≠Layout.pin p (center p r w v) j) : board p r w v a i=board p r w v b i :=
  Layout.fixed _ _ _ _ _ _ l

theorem east (i : Int) (l : center p r w v+↑(Script.center p.length)<i) :
    board p r w v a i=false := Layout.east _ _ _ _ _ l

theorem west (d : Safe p a 0) :
    HiddenTile.Restart.Past (board p r w v a)
      (LampStop.Borrow.Landing.limit (deadline (time p) r w v) (deadline (time p) r w v)) :=
  (installed d r w v).past

theorem alarmAt (d : Safe p a 0) (t : Nat) :
    detector.fires (run (board p r w [] a) t) ↔
      t=alarm (time p) r w [] ∧
      ∃k,k<duration r w ∧ Break (run (launch p r w [] a) k) (origin (time p) r w []-↑k) := by
  rw [(installed d r w []).stationary]
  simp only [Higher.Shift.Layout.sameTest,report,broken,launch]

theorem silence (d : Safe p a 0) (t : Nat) :
    detector.fires (run (board p r w [] a) t) ↔
      t=alarm (time p) r w [] ∧ (found w=true ∨ 0<Layout.total p a) := by
  rw [(installed d r w []).detect,LampStop.Borrow.Script.value,emits,positive,
    Bool.or_eq_true,decide_eq_true_iff]

theorem terminal (d : Safe p a 0) (r : Nat) (w : List Bool) (v : List Job)
    (l : 1≤r) (c : Bool) :
    let i := Layout.slots p a
    let y := run (run (board p r w v a) (Layout.tick p i)) 1
    let q := Layout.site (center p r w v) i
    (y (q+1),y (q+2))=(false,Layout.flag p a) ∧
      Gate y q (Layout.flag p a) (digit i) (digit (i/2)) ∧
      Gate (HiddenTile.Relay.put y (q+2) c) q c (digit i) (digit (i/2)) := by
  have h := Layout.terminal d (center p r w v) (r:=Higher.Shift.Word.span r)
    (f:=Higher.Shift.Word.stream w (jobs (time p) r w v)) (by unfold Higher.Shift.Word.span;omega) c
  simpa only [board,Higher.Shift.Word.stock,Higher.Shift.Word.image,Layout.rowAt] using h

theorem firstBreak (d : Safe p a 0) (z : Layout.total p a=0) (e : found u=false) :
    let W := u++true::w
    let x := launch p r W v a
    let j := origin (time p) r W v
    let t := Higher.Shift.Word.offset r u
    (∀i<t,¬broken x j i) ∧ broken x j t ∧
      (run x (t+1) (j-↑(t+1:Nat)),run x (t+1) (j-↑(t+1:Nat)+1))=(true,false) := by
  have h := installed d r (u++true::w) v
  rw [positive,z,decide_eq_false (Nat.lt_irrefl _)] at h
  have g := Route.first h e
  have y := (Route.digit h).2.2
  rw [emits,e] at y
  exact ⟨g.1,g.2,y⟩

end Rule30.Grid.Revisit.Majority.Signed.Zero.Word
