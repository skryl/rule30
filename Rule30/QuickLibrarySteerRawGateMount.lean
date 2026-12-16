import Rule30.QuickLibrarySteerRawGateBoard

namespace Rule30.Quick.Seven.Library.Steer.RawGate
open Packet Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2048
set_option maxRecDepth 9000
open Rule30.Rotor.Front.Pair.Compass.Queue.Flare (bit)
open Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Pin (Port Fits place)
open Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Pin.Passage (Verdict)
open Rule30.Rotor.Front.Pair.Compass.Queue
open Rule30.DoubleRelay.Bobbin.Track.Quiet.Dock (west)

/-! Supply any chosen raw event to the same gate chain.
The western preparation uses only the two boundary histories
strictly before the first instruction. -/

def finish (t n : Nat) := t+6*n
def start (t n : Nat) := place (finish t n)+4*↑n

def load (x : Row) (t : Nat) (j : Int) (v : List Cmd) : Row := fun i =>
  if i<j-↑t then west t (Flare.Beam.past x t j) (j-1) (layout j v) i else x i

def mount (x : Row) (t : Nat) (i : Int) (v : List Cmd) :=
  let j := start t v.length
  load (Flare.Beam.east x (j-i)) t j v

theorem rays (x : Row) (t : Nat) (j : Int) (v : List Cmd)
    (u : Nat) (i : Int) (l : j-↑t+↑u≤i) : run (load x t j v) u i=run x u i := by
  induction u generalizing i with
  | zero =>
    change load x t j v i=x i
    rw [load,if_neg (by omega)]
  | succ u ih =>
    rw [run,run,Rule30.step,Rule30.step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

theorem source (x : Row) (t : Nat) (i : Int) (v : List Cmd) (u : Nat) (a : Int)
    (h : i-↑t+↑u≤a) :
    run (mount x t i v) u (a+(start t v.length-i))=run x u a := by
  dsimp only [mount]
  rw [rays _ _ _ _ _ _ (by omega),Flare.Beam.translate,Int.add_sub_cancel]

theorem ready (x : Row) (t : Nat) (j : Int) (v : List Cmd) :
    Board (run (load x t j v) t) j v (run x t j) := by
  refine ⟨join (Flare.Beam.past x t j) ?_ ?_,rays _ _ _ _ _ _ (by omega)⟩
  · intro i l
    rw [load,if_pos l]
  intro u
  dsimp only [Flare.Beam.past]
  rw [rays _ _ _ _ _ _ (by omega),rays _ _ _ _ _ _ (by omega)]

theorem beginAt (x : Row) (t : Nat) (i : Int) (v : List Cmd) :
    Board (run (mount x t i v) t) (start t v.length) v (run x t i) := by
  let j := start t v.length
  have h := ready (Flare.Beam.east x (j-i)) t j v
  rw [Flare.Beam.translate,show j-(j-i)=i by omega] at h
  exact h

variable {x : Row} {t : Nat} {s : Bool} {v : List Cmd}

theorem Board.receipt (h : Board (run x t) (start t v.length) v s) :
    Port (run x (finish t v.length)) (place (finish t v.length)) ∧
      run x (finish t v.length) (place (finish t v.length))=eval v s := by
  have q := h.output
  dsimp only [start] at q
  rwa [Int.add_sub_cancel,←run_add] at q

theorem Board.bell (h : Board (run x t) (start t v.length) v s) :
    Verdict (fun u => run x u 2) (eval v s) (Flare.Pin.due (finish t v.length)) := by
  rw [←h.receipt.2]
  exact Flare.Pin.Passage.record h.receipt.1 (Flare.Pin.ready _)

theorem clock (x : Row) (t : Nat) (i : Int) (v : List Cmd) :
    Verdict (fun u => run (mount x t i v) u 2) (eval v (run x t i))
      (Flare.Pin.due (finish t v.length)) := (beginAt x t i v).bell

theorem left (x : Row) (t : Nat) (i : Int) (v : List Cmd) (k : Int) (l : k≤0) :
    mount x t i v k=Flare.bit (38+k) := by
  have h := (Flare.Pin.ready _).exterior (beginAt x t i v).receipt.1 (Nat.zero_le _)
  rw [←show run (mount x t i v) 0 k=mount x t i v k by rfl,h k (by omega)]
  exact Flare.same (by omega)

end Rule30.Quick.Seven.Library.Steer.RawGate
