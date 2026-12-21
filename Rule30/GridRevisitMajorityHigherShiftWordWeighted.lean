import Rule30.GridRevisitMajorityHigherShiftWordDock
import Rule30.GridRevisitMajorityHigherShiftOrbit

/-!
A concrete weighted launch into the moving word receiver. Input
pins reach the oscillator without being mixed into the fitted
word or receiver. Its independent dyadic memory is still available.
-/
namespace Rule30.Grid.Revisit.Majority.Higher.Shift.Word.Weighted
open RingScan (Tape)
open Selector.Weighted (total)
open LampStop.Borrow.Script (Job)
open HiddenTile.Register (detector)
open HiddenTile.Relay (put)
open Lever.Sweep.Patch (Break)
set_option maxHeartbeats 1200000
set_option Elab.async false

def time (s : List Nat) := Layout.contact s 0
def site (s : List Nat) (r : Nat) (w : List Bool) (v : List Job) :=
  origin (time s) r w v-2
def center (s : List Nat) (r : Nat) (w : List Bool) (v : List Job) :=
  site s r w v-Layout.axis s 0 0
def board (s : List Nat) (r : Nat) (w : List Bool) (v : List Job) (a : Tape) :=
  Layout.board s (Word.stock (time s) r w v) a (center s r w v)
def launch (s : List Nat) (r : Nat) (w : List Bool) (v : List Job) (a : Tape) :=
  run (board s r w v a) (time s)
def positive (s : List Nat) (a : Tape) := decide (0<total s a)

variable (s : List Nat) (r : Nat) (w : List Bool) (v : List Job) (a : Tape)
variable {j : Nat}

theorem issued :
    Entry (launch s r w v a) (site s r w v) (positive s a) (Word.stock (time s) r w v) := by
  have z := Layout.first s (Word.stock (time s) r w v) a (center s r w v)
  rw [show Layout.axis s (center s r w v) 0=site s r w v by unfold center Layout.axis;omega] at z
  exact z

theorem installed : Installed (board s r w v a) (positive s a) (time s) r w v := by
  have z := start (issued s r w v a)
  rw [site,Int.sub_add_cancel] at z
  exact z

theorem raw (l : j<s.length) :
    board s r w v a (Layout.pin s (center s r w v) j)=a j := Layout.raw _ _ _ _ l

theorem common (b : Tape) (i : Int) (l : ∀j<s.length,i≠Layout.pin s (center s r w v) j) :
    board s r w v a i=board s r w v b i := Layout.fixed _ _ _ _ _ _ l

theorem east (i : Int) (l : center s r w v<i) : board s r w v a i=false :=
  Layout.east _ _ _ _ _ l

theorem west :
    HiddenTile.Restart.Past (board s r w v a)
      (LampStop.Borrow.Landing.limit (deadline (time s) r w v) (deadline (time s) r w v)) :=
  (installed s r w v a).past

theorem alarmAt (t : Nat) :
    detector.fires (run (board s r w [] a) t) ↔
      t=alarm (time s) r w [] ∧
      ∃k,k<duration r w ∧ Break (run (launch s r w [] a) k) (origin (time s) r w []-↑k) := by
  rw [(installed s r w [] a).stationary]
  simp only [Layout.sameTest,report,broken,launch]

theorem silence (t : Nat) :
    detector.fires (run (board s r w [] a) t) ↔
      t=alarm (time s) r w [] ∧ (found w=true ∨ 0<total s a) := by
  rw [(installed s r w [] a).detect,LampStop.Borrow.Script.value,emits,positive,
    Bool.or_eq_true,decide_eq_true_iff]

theorem retained :
    Sweep.Last (run (board s r w v a) (Orbit.arrival s a)) (Orbit.entry s a (center s r w v))
      (span r) (total s a) :=
  Sweep.finish (Orbit.ready s a (span r) (stream w (jobs (time s) r w v)) (center s r w v))

theorem real (d : total s a=0) (u : List Bool) (e : found u=false) :
    let z := u++true::w
    let x := launch s r z v a
    let p := site s r z v
    let j := ray r u
    let t := offset r u+1
    let q := p+2-↑t
    let y := run x t
    (∀i<j,behind x p i=false) ∧ behind x p j=true ∧
    (∀n<offset r u,¬broken x (p+2) n) ∧ broken x (p+2) (offset r u) ∧
    (y q,y (q+1))=(true,false) ∧ step (put y q false) (q+1)=(!step y (q+1)) ∧
      run (put y q false) 2 q=(!run y 2 q) := by
  have h := issued s r (u++true::w) v a
  rw [positive,d,decide_eq_false (Nat.lt_irrefl _)] at h
  have g := firstCell h e
  have z := (start h).first e
  exact ⟨g.1,g.2,z.1,z.2,trigger h e⟩

theorem corrected (d : total s a=0) (u : List Bool) (e : found u=false) (n : Nat) :
    let z := u++true::w
    let T := time s+(offset r u+1)
    let j := origin (time s) r z []-↑(offset r u+1:Nat)
    let y := run (board s r z [] a) T
    (y j,y (j+1))=(true,false) ∧
      (detector.fires (run (put y j false) n) ↔ n+T=alarm (time s) r z [] ∧ found w=true) := by
  have h := installed s r (u++true::w) [] a
  rw [positive,d,decide_eq_false (Nat.lt_irrefl _)] at h
  exact h.erase e n

end Rule30.Grid.Revisit.Majority.Higher.Shift.Word.Weighted
