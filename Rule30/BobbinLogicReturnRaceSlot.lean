import Rule30.BobbinLogicReturnRaceDual

/-! A competing event may preserve the outstanding timer. The two
sources of signals flank a live unary register. A signal from either
side doubles the register. A quiet interval leaves it unchanged. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Race.Merge
open Drift (Sends Wait flat single)
open Reel (ticks)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

def tail : Tape := [4,2,2,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,1,1]
def arrival := 4::(rightSignal++tail)
def emission := rightSignal++(tail++[4])

theorem close : 4::emission=arrival++[4] := rfl

/-- Ordinary and interrupted transitions can have independent destinations. -/
def branch (b : Bool) (u v : Tape) :=
  if b then Dual.pair (tail++[4]) u v else single (Dual.pair tail u v)

def signal (b : Bool) := if b then emission else arrival

theorem normal (b : Bool) (u v : Tape) : Wait 29 (branch b u v) u := by
  cases b
  · exact Sends.thenRun (Drift.single_ok _) (Dual.normal tail u v)
  exact Dual.normal (tail++[4]) u v

theorem interrupted (b : Bool) (u v : Tape) :
    Sends (signal b) (branch b u v) (signal b) v := by
  cases b
  · exact Sends.thenRun (Drift.single_ok _) (Dual.other tail u v)
  exact Dual.other (tail++[4]) u v

def ready (b : Bool) (u v : Tape) :=
  Wait 29 u v ∧ Sends (signal b) u (signal b) v

theorem hold (b : Bool) (u : Tape) : ready b (branch b u u) u :=
  ⟨normal ..,interrupted ..⟩

theorem empty (b : Bool) : ready b [] [] :=
  ⟨Sends.empty _,Sends.empty _⟩

def fire (w : Tape) := Drift.convert arrival emission w

theorem active (w : Tape) : Sends arrival (fire w) emission w :=
  Drift.realizes _ _ _ rfl

theorem charge (b : Bool) (n : Nat) :
    Sends (signal b) (ticks 1 n) (signal b) (ticks 1 (2*n)) := by
  have h : Sends (signal b) [1] (signal b) (ticks 1 2) := by
    apply Reel.sound
    cases b <;> decide +kernel
  rw [ticks,ticks,Action.rep.mul]
  exact Scale.copies h n

theorem retain (n : Nat) : Wait 29 (ticks 1 n) (ticks 1 n) := by
  apply Reel.copies
  apply Reel.sound
  decide +kernel

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Race.Merge
