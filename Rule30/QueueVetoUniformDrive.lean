import Rule30.QueueVetoUniformInverse

/-! A fixed terminal row can replace the blank-release template.
It does not alter any downstream gate's eastern observations. -/
namespace Rule30.QueueVeto.Frontier.Uniform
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
open Duet (Entry lay prepare)

def terminal (n : Nat) : Row := fun i => barrier n (i-↑(9*n+9:Nat))
def final (n : Nat) := Duet.lay (Frontier.last n) false (terminal n)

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

private theorem pair {x x' y y' : Row} {j : Int} {e p : Bool}
    (a : Entry x j (lay j p y) e) (d : Entry x' j (lay j p y') e)
    (u : ∀ i≥j, x i=x' i) (i : Int) (h : j-7≤i) :
    run x 9 i=run x' 9 i := by
  apply light_cone
  intro r l _
  by_cases f : j≤r
  · exact u r f
  by_cases z : r=j-1
  · rw [z,a.2.1,d.2.1]
  rw [a.1 _ (by omega),d.1 _ (by omega),Duet.lay,Duet.lay,if_neg (by omega),if_neg (by omega)]

theorem stages {x x' y y' : Row} {j : Int} {e : Bool} {u : Word}
    (a : Entry x j (Duet.prepare j u y) e) (d : Entry x' j (Duet.prepare j u y') e)
    (g : y (j-7*↑u.length-1)=false) (m : y' (j-7*↑u.length-1)=false)
    (f : ∀ i≥j, x i=x' i) :
    ∀ i≥j-7*↑u.length, run x (9*u.length) i=run x' (9*u.length) i := by
  induction u generalizing x x' j e with
  | nil => simpa [run] using f
  | cons p u ih =>
    rw [List.length_cons,show j-7*↑(u.length+1)-1=j-7-7*↑u.length-1 by omega] at g m
    rw [List.length_cons,show j-7*↑(u.length+1)=j-7-7*↑u.length by omega,
      show 9*(u.length+1)=9+9*u.length by omega,run_add,run_add]
    rw [Duet.prepare] at a d
    exact ih (a.next (Duet.prepare.reserve _ _ _ g)) (d.next (Duet.prepare.reserve _ _ _ m))
      g m (pair a d f)

theorem lastInput :
    Entry (run (chain w b) (9*w.length)) (Frontier.last w.length) (final w.length)
      (Duet.fold w (!b)) :=
  Duet.Entry.through (gateInput w b) (Duet.low _ _ _)

theorem past (i : Int) (l : 0≤i) :
    frame (chain w b) (9*w.length+9) i=frame (train w b) (9*w.length+9) i := by
  have h : ∀ i≥edge w.length, chain w b i=train w b i := by
    intro j a
    simp only [chain,train,if_neg (Int.not_lt.mpr a)]
  have d := stages (gateInput w b) (input w b) (Duet.low _ _ _) (Duet.low _ _ _) h
  rw [frame,frame,run_add,run_add]
  exact pair (lastInput w b) (lastGate w b) d _ (by unfold Frontier.last edge;omega)

end Rule30.QueueVeto.Frontier.Uniform
