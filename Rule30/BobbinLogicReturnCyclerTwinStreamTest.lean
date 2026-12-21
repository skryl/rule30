import Rule30.BobbinLogicReturnCyclerTwinStreamGate

/-! The actual count train, threshold test and binary bank updates.
Five banks pay for an entire update, regardless of the payload. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Stream.Parallel.Switch
open HiddenTile.Ivy.Fifo (Word)
open Drift (Sends)
open Reel (ticks)
open Reel.Dial (shift address)
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1900000

def slot (a : Digit) := ticks 3 (4-a.val) ++ ticks 0 5 ++ ticks 3 (a.val+1)
def test (a : Digit) : Cell :=
  .join (.join (.count 3) (.fixed (slot a))) (translate Reel.Dial.four)
def trigger (a : Digit) : Cell :=
  .join (.join (.fixed (Exact.key 0 ⟨0,before⟩)) (test a))
    (.fixed (Exact.key 0 ⟨0,after⟩))

theorem locate (p a : Digit) :
    Sends [p] (slot a) [p] (ticks (address p a) 5) := by
  apply Reel.sound
  decide +revert +kernel

theorem pick (v : Word) (a : Digit) :
    Sends [0] (material v (test a)) [0] (ticks (address (phase v.length) a) 5) := by
  let p := phase v.length
  have h : Sends [0] (ticks 3 v.length) [p] [] := by
    have g := shift 0 v.length
    rw [show ∀ d : Digit, 0+d=d by decide] at g
    exact g
  have e := (shift p v.length).join ((shift (p+p) v.length).join
    ((shift (p+p+p) v.length).join (shift (p+p+p+p) v.length)))
  change Sends [p] (material v (translate Reel.Dial.four)) [p+p+p+p+p] [] at e
  rw [show ∀ d : Digit, d+d+d+d+d=0 by decide] at e
  have f := (h.join (locate p a)).join e
  rw [List.nil_append,List.append_nil] at f
  exact f

def bit (a : Digit) (v : Word) := phase v.length != a

theorem response (a : Digit) (v : Word) :
    let b := bit a v
    Sends (clock b) (material v (trigger a)) (rest b++[0]) [] := by
  have l := Sends.row (Exact.unlock 0 ⟨0,before⟩)
  have r := Sends.row (Exact.unlock 0 ⟨0,after⟩)
  have h := ((l.join (pick v a)).join r).thenRun (fired _)
  have e (p q : Digit) : (address p q != 4)=(p != q) := by decide +revert
  dsimp only at h ⊢
  rw [e] at h
  exact h

theorem swapOne (b i : Bool) :
    Sends (clock b) [numeral (!i)] (clock b) (bank (change b i)) := by
  apply Reel.sound
  cases b <;> cases i <;> decide +kernel

theorem swap (b : Bool) (v : Word) :
    Sends (clock b) (bank (invert v)) (clock b) (bank (run v [b])) := by
  induction v with
  | nil => exact Sends.empty _
  | cons i v ih =>
    rw [run,run,List.flatMap_cons,bank,bank,List.map_append]
    exact (swapOne b i).join ih

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Stream.Parallel.Switch
