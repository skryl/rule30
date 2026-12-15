import Rule30.DoubleTapePentTagRun

/-!
Mount the fixed cyclic tag command stream in front of the site-2 clock.
The terminal stencil and the entire lower tape are common to all inputs.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Tag
open Rule30.Two.Feedback.Five.Watch
open Rule30.Rotor.Front.Pair.Compass.Queue.Flare
set_option Elab.async false

def steps (r : Nat) := 4*(r+1)
def age (r : Nat) := ticks (steps r)
def pin (r : Nat) := Window.pin (age r)
def date (r : Nat) := Window.date (age r)
def target (r : Nat) := Window.target (age r)
def base (r : Nat) (q : State) := init (steps r) (target r) q
def place (r : Nat) (x : Row) : Row := fun j => x (j-(pin r+2))
def board (r : Nat) (q : State) := place r (base r q)

variable {x : Row} {q : State} {r n : Nat}

theorem moved (r n : Nat) (x : Row) : run (place r x) n=place r (run x n) := by
  funext j
  exact Recurrent.translate _ _ _ _

theorem atPin (r : Nat) (x : Row) : place r x (pin r)=x (-2) := by
  rw [place,show pin r-(pin r+2)= -2 by omega]

theorem only (r : Nat) (j : Int) : board r 0 j≠board r 4 j ↔ j=pin r := by
  rw [board,board,place,place,base,base,single];omega

theorem readback (q : State) (l : n≤steps r) :
    let z : Row := fun j => run (board r q) (ticks n) (j+(pin r+2))
    read z=labelAt q n ∧ word (phase n) (read z)=(source q n).tape := by
  simp only [board,moved,place,Int.add_sub_cancel]
  exact tracked q (target r) l

theorem receiver (h : Down x (target r)) (m : Mode x q) :
    Key.Open (place r x) (Window.index (age r)) true ∧ place r x (pin r)=decide (q≠0) := by
  refine ⟨Window.stencil ?_,(atPin ..).trans (bit m).1⟩
  intro j hj
  change place r x (j+Window.pin (age r))=_
  rw [place,show j+Window.pin (age r)-(pin r+2)=j+(-2) by unfold pin;omega]
  exact h _ hj

theorem contact (r : Nat) (q : State) :
    Key.Open (run (board r q) (age r)) (Window.index (age r)) true ∧
    run (board r q) (age r) (pin r)=decide (q≠0) := by
  obtain ⟨h,m⟩ := progress q (steps r) 0 (target r)
  rw [load] at h
  rw [steps,closed] at m
  rw [board,moved]
  have e := receiver h m
  rw [(show ∀ s : State, decide (collapse s≠0)=decide (s≠0) by decide +kernel) q] at e
  exact e

theorem report (r : Nat) (q : State) :
    Window.Report (board r q) (decide (q≠0)) (date r) := by
  have a := Window.result (contact r q).1
  rw [←(contact r q).2];exact a

theorem clock (r : Nat) (q : State) :
    Window.Rhythm (board r q) (decide (q≠0)) 0 (date r+1) := by
  rw [←(contact r q).2]
  exact Window.beat (contact r q).1

theorem quiet (r t : Nat) : run (board r 0) t 2=Column.Heartbeat.high 0 t := by
  simpa only [Nat.zero_add] using (clock r 0).quiet rfl t

theorem first (r t : Nat) (q : State) :
    Column.Heartbeat.breaks (board r q) t ↔
      Halts CTS.next CTS.halted (CTS.initial program (word 0 q)) ∧ t=date r+1 := by
  rw [(clock r q).first,decide_eq_true_eq,halts]

theorem detection (r : Nat) (q : State) :
    Halts CTS.next CTS.halted (CTS.initial program (word 0 q)) ↔
      ∃ t, Column.Heartbeat.lost (board r q) t := by
  have a := Window.armed (contact r q).1
  rw [Column.Heartbeat.local_test a,(report r q).hears,halts,decide_eq_true_eq]

theorem blankRight (r : Nat) (q : State) (j : Int) (h : pin r+46≤j) : board r q j=false := by
  exact right _ _ _ _ (by omega)

def code : List Bool → State
  | [a,b] => start a b
  | _ => 3

def encoder (r : Nat) : Encoding where
  left := Rounds.left
  right := ⟨[false],by decide⟩
  start _ := Queue.Flare.site 0
  data w := List.ofFn fun i : Fin (pin r+46-Queue.Flare.site 0).toNat =>
    board r (code w) (Queue.Flare.site 0+↑i.val)

theorem row (r : Nat) (w : List Bool) : (encoder r).row w=board r (code w) := by
  funext j
  rw [Encoding.row]
  dsimp only [encoder]
  split
  · rename_i h
    rw [(Window.armed (contact r (code w)).1).1 j h]
    simp only [Rounds.left,Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
    exact same (by omega)
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [show Queue.Flare.site 0+↑(j-Queue.Flare.site 0).toNat=j by omega]
  rename_i h
  rw [List.length_ofFn] at h
  rw [blankRight _ _ _ (by omega)]
  simp [Period.read]

/-- The fixed oscillator, two successive zeros and the spatial word 000
    each detect precisely the cyclic tag computations which empty. -/
theorem correct (r : Nat) (a b : Bool) :
    let x := (encoder r).row [a,b]
    let p := Halts CTS.next CTS.halted (CTS.initial program [a,b])
    (p ↔ ∃ t, Column.Heartbeat.lost x t) ∧
    (p ↔ Column.detects x) ∧ (p ↔ Window.alarm.eventually x) ∧
    (∀ t,Column.Heartbeat.breaks x t ↔ p ∧ t=date r+1) := by
  rw [row]
  dsimp only [code]
  have h := detection r (start a b)
  have f := first r
  rw [initial] at h
  refine ⟨h,?_,?_,?_⟩
  · rw [(report ..).hears,decide_eq_true_eq,←halts,initial]
  · rw [(report ..).ever,decide_eq_true_eq,←halts,initial]
  intro t
  rw [f,initial]

theorem exampleCoordinates :
    (age 0,pin 0,date 0,ticks 2)=(26264,227685,481629,13132) := by decide +kernel

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Tag
