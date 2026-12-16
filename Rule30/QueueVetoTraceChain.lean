import Rule30.QueueVetoTraceShift

/-! Evaluate the train with arbitrary independent choices to toggle
the two physical writes of each gate. Its final accumulator accounts
for each edit by XOR. The western clearance remains exact. -/
namespace Rule30.QueueVeto.Frontier.Trace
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
open Duet (change repeatAt prepare fold)

private theorem xor (v : Word) (e a : Bool) : fold v (e ^^ a)=(fold v e ^^ a) := by
  cases a
  · simp
  simp only [Bool.xor_true,folded,Parity.inverse]

theorem drive {x y : Row} {j : Int} {e : Bool} {w : Word}
    (h : Duet.Entry x j (prepare j w y) e) (l : y (j-7*↑w.length-1)=false)
    (u : Edits) (g : u.length=w.length) :
    Duet.Entry (cycle x j u (9*w.length)) (j-7*↑w.length) y (fold w e ^^ score u) := by
  induction w generalizing x j u e with
  | nil =>
    cases u with
    | nil => simpa [score,cycle,run] using h
    | cons => simp at g
  | cons p w ih =>
    cases u with
    | nil => simp at g
    | cons z u =>
      rcases z with ⟨a,b⟩
      simp only [List.length_cons,Nat.succ.injEq] at g
      rw [List.length_cons,show j-7*↑(w.length+1)-1=j-7-7*↑w.length-1 by omega] at l
      rw [prepare] at h
      have q := h.pair (prepare.reserve _ _ _ l) a b
      rw [show ((e ^^ (p ^^ a)) ^^ b)=((e ^^ p) ^^ (a ^^ b)) by
        cases e <;> cases p <;> cases a <;> cases b <;> decide] at q
      have f := ih q l u g
      rw [xor,Bool.xor_assoc] at f
      rw [List.length_cons,show j-7*↑(w.length+1)=j-7-7*↑w.length by omega,cycle,
        if_neg (by omega),if_neg (by omega),show 9*(w.length+1)-9=9*w.length by omega,
        fold,score]
      exact f

variable (w : Word) (b sel : Bool) (u : Edits)

def ideal := cycle (change (train w b) (edge w.length) sel) (edge w.length) u
def result := bit w b ^^ sel ^^ score u

theorem release (g : u.length=w.length) :
    (∀ i<↑(ready w.length), ideal w b sel u (ready w.length) i=false) ∧
    ideal w b sel u (ready w.length) (↑(ready w.length))=result w b sel u := by
  have a : Duet.Entry (ideal w b sel u (9*w.length)) (last w.length)
      (gate (last w.length)) (Duet.fold w ((!b) ^^ sel) ^^ score u) :=
    drive (change.apply (input w b) sel) (Duet.low _ _ _) u g
  have h := drop a
  rw [xor,folded,Parity.inverse,show last w.length-16=↑(9*w.length:Nat) by
    unfold last edge;omega] at h
  have d : ideal w b sel u (ready w.length)=run (ideal w b sel u (9*w.length)) 10 := by
    unfold ideal ready
    rw [←g,onward]
  rw [d]
  constructor
  · exact fun i l => by
      rw [show i=i-↑(10:Nat)+↑(10:Nat) by omega]
      exact h.1 _ (by unfold ready at l;omega)
  have p := h.2.1
  rw [frame,show ↑(9*w.length:Nat)+↑(10:Nat)=(↑(ready w.length):Int) by
    unfold ready;omega] at p
  exact p.trans (by unfold result;cases bit w b <;> cases sel <;> cases score u <;> decide)

end Rule30.QueueVeto.Frontier.Trace
