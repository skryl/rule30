import Rule30.GridRevisitPhaseForkWakeSubtractRoute
import Rule30.HiddenTileRestartGrowth
import Rule30.LampStopBorrowTriple

/-!
The first command cell arrives with an entire nine-pair staggered
state. On the high branch seven bits beyond the certified pulse
are unknown. Evaluating all 128 continuations gives only two
possible 18-cell windows, with the same trimmed staggered state.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Front
open HiddenTile (Strip)
open HiddenTile.Relay (play evolve)
open Ruler (frame)
open Diagonal (Digit)
open Diagonal.Packets (readAt)
open LampStop.Borrow.Triple
set_option maxHeartbeats 3500000
set_option maxRecDepth 4500

def window (c b : Bool) := if c then (if b then 0x3a842 else 0x1a842) else 0x5b20

theorem checked : ∀s : Fin 128,
    play (2^39*s.val+0x1c1038d480) 14%2^18=window true false ∨
    play (2^39*s.val+0x1c1038d480) 14%2^18=window true true := by
  decide +kernel

theorem detail {x : Row} {j : Int} {c : Bool}
    (g : Strip x j (Table.size false c c) (Table.detail false c c)) :
    ∃b,Strip (frame x 14) j 18 (window c b) := by
  cases c with
  | false => exact ⟨false,(evolve g 14).trim (by decide) (by decide +kernel)⟩
  | true =>
    obtain ⟨s,l,h⟩ := HiddenTile.Restart.packed x (j+39) 7
    have w : Strip x (j+39-↑(39:Nat)) 39 0x1c1038d480 := by
      rw [show j+39-↑(39:Nat)=j by omega];exact g
    have z := evolve (HiddenTile.Pace.join w h (by decide)) 14
    rw [show j+39-↑(39:Nat)=j by omega] at z
    rcases checked ⟨s,l⟩ with e|e
    · exact ⟨false,z.trim (by decide) e⟩
    exact ⟨true,z.trim (by decide) e⟩

theorem active (a m : Nat) (v : List Digit) (c : Bool) :
    ∃b,Strip (Route.contact a m v c) Route.ray 18 (window c b) := by
  have h : Loop.Incoming (Route.source a m v c) (Route.index a m v) c 0 :=
    (Loop.incoming _ _ _).congr (First.pad.east _ _ _ _)
  have e := h.2.2
  rw [Nat.sub_zero] at e
  have g := detail e
  rw [Route.contact,show Route.date a m v=Loop.due (Route.index a m v)+14 by
      unfold Route.date Loop.due;omega,Ruler.add]
  exact g

def pairs (z i : Nat) : Nat → List Digit
  | 0 => []
  | n+1 => (z.testBit i,z.testBit (i+1))::pairs z (i+2) n

theorem bits {x : Row} {j : Int} {z : Nat} (h : Strip x j 18 z)
    (n i : Nat) (l : i+2*n≤18) :
    flat x (j+↑i) 0 n=pairs z i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [flat,pairs,show j+↑i+2=j+↑(i+2:Nat) by omega,ih _ (by omega),readAt,run,
      Int.natCast_zero,Int.sub_zero,show j+↑i+1-1=j+↑i by omega,
      show j+↑i+1=j+↑(i+1:Nat) by omega,h i (by omega),h (i+1) (by omega)]

def initial (c : Bool) := (if c then [1,2,1,2,2,0,2,1,2] else
    [0,0,1,2,1,2,2,2,0]).map digit

theorem stagger (a m : Nat) (v : List Digit) (c : Bool) :
    trim (line (Route.contact a m v c) Route.ray 0 9)=initial c := by
  obtain ⟨b,h⟩ := active a m v c
  have e := bits h 9 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at e
  rw [driven,e]
  cases c <;> cases b <;> decide +kernel

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Front
