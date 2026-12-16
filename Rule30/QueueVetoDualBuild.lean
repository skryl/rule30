import Rule30.QueueVetoDualResult

/-! Purely backward synthesis. Reuse the width-only gate drives with
one extra fixed two-step drive for the OR gate. The complete launch
pattern and sensor scaffold use no gate outcome or rank search. -/
namespace Rule30.QueueVeto.Frontier.Dual
open Rotor.Front.Pair.Compass hiding bit
open Queue.Tower.Sentry.Canal hiding first
open Queue.Fast (Clock Top)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body parse State Move)
open Ruler (frame)
open Pulse (Word)
open Copper.Pad (program first second)
open CyclicScan
open Parity (bit odd total)
open Repetition
open Uniform (epoch launch arrival instant slot)
open Uniform.Decoy (signalAt emptyAt)
open Duet (Entry)
open Uniform (back)

def corridor (n : Nat) := back Uniform.blank (strip (cut n-3)) (cut n) (flight n) 0
def barrier (n : Nat) := back high (corridor n) 0 1 3
def terminal (n : Nat) : Row := fun i => barrier n (i-↑(9*n+9:Nat))
def final (n : Nat) := Duet.lay (Frontier.last n) false (terminal n)

theorem low (n : Nat) (i : Int) (l : cut n≤i) : corridor n i=false :=
  Uniform.east _ _ _ _ _ i l

theorem due (n : Nat) (i : Int) (l : i<cut n) :
    frame (corridor n) (flight n) i=strip (cut n-3) i := by
  apply Uniform.reverse _ _ _ l
  intro t a k _
  clear a
  have e : frame Uniform.blank t=Uniform.blank := by
    induction t with
    | zero => exact Ruler.origin _
    | succ t ih => funext i;rw [HiddenTile.advance,ih];rfl
  rw [e,Nat.zero_testBit]
  rfl

theorem fromWest (n : Nat) (i : Int) (l : i<0) :
    frame (barrier n) 1 i=corridor n i := by
  apply Uniform.reverse _ _ _ l
  intro t a k b
  rw [show t=0 by omega,Ruler.origin]
  rcases (show k=0 ∨ k=1 by omega) with rfl|rfl <;> rfl

theorem guardHigh (n : Nat) : barrier n (-1)=true := by
  have a := fromWest n (-1) (by omega)
  have e : cut n≤ -1 := by
    have p : 0<half n := Nat.two_pow_pos _
    unfold cut flight
    omega
  have h : barrier n (-1+1)=true := Uniform.east _ _ _ _ _ _ (by omega)
  rw [low n _ e,HiddenTile.advance,Ruler.origin,h,localRule] at a
  simpa using a

variable (w : Word) (b : Bool)

def board := Duet.prepare (edge w.length) w (final w.length)
def chain : Row := fun i =>
  if i<edge w.length then board w i else
  if i=edge w.length then !b else decide (i=crown w.length)
def packet := back (chain w b) (chain w b) (crown w.length) (launch w.length) 1
def seed := Copper.place (packet w b) (shift w.length)

theorem gateInput : Entry (chain w b) (edge w.length) (board w) (!b) := by
  refine ⟨fun i h => by rw [chain,if_pos (by omega)],?_,by simp [chain]⟩
  rw [chain,if_pos (by omega)]
  exact Duet.prepare.reserve _ _ _ (Duet.low _ _ _)

theorem lastInput :
    Entry (run (chain w b) (9*w.length)) (Frontier.last w.length) (final w.length)
      (Duet.fold w (!b)) :=
  Duet.Entry.through (gateInput w b) (Duet.low _ _ _)

theorem past (i : Int) (l : 0≤i) :
    frame (chain w b) (9*w.length+9) i=frame (train w b) (9*w.length+9) i := by
  have h : ∀ i≥edge w.length, chain w b i=train w b i := by
    intro j a
    simp only [chain,train,if_neg (Int.not_lt.mpr a)]
  have d := Uniform.stages (gateInput w b) (input w b) (Duet.low _ _ _) (Duet.low _ _ _) h
  rw [frame,frame,run_add,run_add]
  apply light_cone
  intro r f _
  by_cases u : Frontier.last w.length≤r
  · exact d _ u
  have a := lastInput w b
  have q := lastGate w b
  by_cases z : r=Frontier.last w.length-1
  · rw [z,a.2.1,q.2.1]
  have t : ¬r<Frontier.last w.length-16 := by unfold Frontier.last edge;omega
  rw [a.1 _ (by omega),q.1 _ (by omega),final,gate,Duet.lay,Duet.lay,if_neg t,if_neg t]

end Rule30.QueueVeto.Frontier.Dual
