import Rule30.QuickLibrarySteerSwitchBellBoard

namespace Rule30.Quick.Seven.Library.Steer.Switch.Bell
open Packet Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2048
set_option maxRecDepth 9000
open Rule30.Rotor.Front.Pair.Compass.Queue.Flare (bit)
open Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Pin (Port Fits place)
open Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Pin.Passage (Verdict)
open Rule30.Rotor.Front.Pair.Compass.Queue

/-! All command words of a given length share the receiver
position, the exact deadline and the same periodic exteriors. -/

def period (n : Nat) := 81*n+2
def origin (n : Nat) := place (period n)+1+30*↑n
def code (v : List Op) (s : Bool) : Row := fun i =>
  let j := origin v.length
  if i<j then layout j v i else (Duet.bits s).testBit (i-j).toNat

theorem loaded (v : List Op) (s : Bool) : Board (code v s) (origin v.length) v s := by
  refine ⟨fun i l => if_pos l,?_⟩
  intro i _
  simp only [code,if_neg (show ¬origin v.length+↑i<origin v.length by omega)]
  rw [show (origin v.length+↑i-origin v.length).toNat=i by omega]

variable {x : Row} {j : Int} {s : Bool} {v : List Op}

theorem Board.result (h : Board x j v s) :
    let a := j-30*↑v.length-1
    Port (run x (period v.length)) a ∧ run x (period v.length) a=(!eval v s) := by
  have g := Board.prefixRun (v:=[]) v (by rw [List.append_nil];exact h)
  dsimp only
  rw [period,run_add]
  refine opened g.west ?_ g.data
  have e := g.east 0 (by cases eval v s <;> decide)
  rw [Int.natCast_zero,Int.add_zero] at e
  rw [←e]
  cases eval v s <;> decide

theorem port (h : Board x (origin v.length) v s) :
    Port (run x (period v.length)) (place (period v.length)) ∧
    run x (period v.length) (place (period v.length))=(!eval v s) := by
  have q := h.result
  dsimp only [origin] at q
  rwa [show place (period v.length)+1+30*↑v.length-30*↑v.length-1=place (period v.length)
    by omega] at q

theorem alarm (h : Board x (origin v.length) v s) :
    Verdict (fun t => run x t 2) (!eval v s) (Flare.Pin.due (period v.length)) := by
  have q := port h
  rw [←q.2]
  exact Flare.Pin.Passage.record q.1 (Flare.Pin.ready _)

theorem left (v : List Op) (s : Bool) (i : Int) (l : i≤0) :
    code v s i=bit (38+i) := by
  have h := (Flare.Pin.ready _).exterior (port (loaded v s)).1 (Nat.zero_le _)
  rw [←show run (code v s) 0 i=code v s i by rfl,h i (by omega)]
  exact Flare.same (by omega)

theorem blank (v : List Op) (s : Bool) (i : Int) (l : origin v.length+11≤i) :
    code v s i=false := by
  rw [code,if_neg (by omega)]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by cases s <;> decide :
    Duet.bits s<2^11) (Nat.pow_le_pow_right (by decide) (by omega)))

theorem parityAlarm (w : List Bool) (s : Bool) :
    Verdict (fun t => run (code (flips w) s) t 2) (!(s ^^ parity w))
      (Flare.Pin.due (period w.length)) := by
  have q := alarm (loaded (flips w) s)
  rwa [acts,show (flips w).length=w.length by simp [flips]] at q

end Rule30.Quick.Seven.Library.Steer.Switch.Bell
