import Rule30.BobbinLogicDial

/-! Every address has its own one-hot signal. Five copies of the fresh
count shift the table cursor once and restore it at the end. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Reel.Dial
open Drift (Sends flat)
set_option Elab.async false

def address (p a : Digit) : Digit := p + (4-a)
def slot (a : Digit) := ticks 3 (4-a.val) ++ ticks 0 25 ++ ticks 3 (a.val+1)
def four : Form := .join .pulse (.join .pulse (.join .pulse .pulse))
def test (a : Digit) : Form := .join (.join .pulse (.literal (slot a))) four

theorem slot_ok (p a : Digit) :
    Sends [p] (slot a) [p] (ticks (address p a) 25) := by
  apply sound
  decide +revert +kernel

theorem addressed (p a : Digit) : address p a = 4 ↔ p = a := by decide +revert

theorem shift (p : Digit) (N : Nat) :
    Sends [p] (ticks 3 N) [p + phase N] [] := by
  have h : ticks 3 N = Drift.shifts N := by
    induction N with
    | zero => rfl
    | succ N ih =>
      rw [ticks,Action.rep,←ticks,ih,Drift.shifts,Drift.shifts,List.replicate_succ]
      rfl
  rw [h]
  exact Sends.row (Drift.moved p N)

theorem forward (N : Nat) (a : Digit) :
    Sends [0] (material N (test a)) [0] (ticks (address (phase N) a) 25) := by
  let p := phase N
  have h : Sends [0] (ticks 3 N) [p] [] := by
    have g := shift 0 N
    rw [show ∀ d : Digit, 0+d=d by decide] at g
    exact g
  have e := (shift p N).join ((shift (p+p) N).join
    ((shift (p+p+p) N).join (shift (p+p+p+p) N)))
  change Sends [p] (material N four) [p+p+p+p+p] [] at e
  rw [show ∀ d : Digit, d+d+d+d+d=0 by decide] at e
  have f := (h.join (slot_ok p a)).join e
  rw [List.nil_append,List.append_nil] at f
  exact f

/-- The first four entries isolate a block of 50 positions. The other
seventeen keep the histories aligned and shorten the marked block. -/
def isolate : Tape := [1,1,2,3,2,4,4,3,3,0,2,3,1,3,1,1,1,4,0,1,0]
def marked : Tape := [1,2,1,2,3,3,0,1,3,4,3,4,3,4,1,1,3,4,0,3,0,4,0,1,0,3,4,1,2,1,1,2,3,2,0,0,2,2,2,2,2,2]
def signal (p a : Digit) := if p = a then marked else []

theorem filter_ok (d : Digit) :
    Sends isolate (ticks d 25) isolate (if d = 4 then marked else []) := by
  apply sound
  decide +revert +kernel

def route : Tape := 0 :: isolate

theorem test_ok (N : Nat) (a : Digit) :
    Sends route (material N (test a)) route (signal (phase N) a) := by
  have h := (forward N a).thenRun (filter_ok _)
  simp only [addressed] at h
  exact h

end Rule30.ForwardLoom.Bobbin.Fifo.Reel.Dial
