import Rule30.QueueVetoDualSource

/-! A diagnostic on the generated ray is meaningful to both devices.
On a draining source it rules out every parse at the final address.
On a live source it removes the true generated head from every parse. -/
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

variable (w : Word) (b : Bool)

theorem alteredAt (t : Nat) (l : visit w b≤t) :
    Rightmost (view w.length (altered w b) t) ((clock w b).row t)
      ((clock w b).tap (rank w.length)) := by
  have h : Rightmost (Duet.change (clean w b (visit w b)) (headSpot w b) true)
      (clean w b (visit w b)) (headSpot w b) := by
    constructor
    · rw [Duet.change.bit];simp
    intro i a;exact Duet.change.other _ _ _ (by omega)
  have p := h.after (t-visit w b)
  unfold clean at p
  rw [←run_add,Nat.add_sub_of_le l] at p
  have m : Rightmost (altered w b t) (clean w b t) (point w.length t (pin w b)) := by
    rw [show point w.length t (pin w b)=headSpot w b+↑(t-visit w b) by
      unfold headSpot point;omega]
    change Rightmost (Trace.edit _ (visit w b) (headSpot w b) _) _ _
    rw [Trace.edit,if_neg (by omega)]
    exact p
  rw [tap,row]
  constructor
  · exact m.1
  intro i a
  exact m.2 _ (by unfold point;omega)

private theorem excluded {c : Clock} {j t m : Nat} {x : Row} {a : Word}
    (q : c.E+t=age j a) (d : Rightmost x (c.row t) (c.tap j))
    (v : Word) : ¬parse c m x j v=true := by
  intro p
  have h := Coupler.Rank.shared q d p (by unfold Clock.tap;omega)
    (show j+1≤Queue.Binary.bits c m j v by unfold Queue.Binary.bits;omega)
  rw [Queue.Binary.digit,Queue.Binary.digit] at h
  exact Int.not_le.mpr (c.decrease _) (h.mp rfl)

theorem lostEmpty (m : Nat) (v : Word) :
    ¬parse (clock w b) m (view w.length (altered w b) (emptyAt w.length))
      (command w.length+1) v=true := by
  have a : (clock w b).E+emptyAt w.length=age (rank w.length) [] :=
    Uniform.Decoy.emptyAge w b
  exact excluded a (alteredAt w b _ (Nat.le_of_lt (window w b).2)) v

theorem lostOne (h : bit w b=true) (m j : Nat) (v : Word) :
    ¬parse (clock w b) m (view w.length (altered w b)
      (instant w b (command w.length))) j (true::v)=true := by
  have a := (priced w b (command w.length) (Or.inl h)).2.1
  rw [completed,h] at a
  have f := (Uniform.generatedAt w b).1
  rw [h,if_pos rfl] at f
  have q := (Uniform.Decoy.timing w.length).2.1
  have d := alteredAt w b (instant w b (command w.length)) (by have := window w b;omega)
  exact Queue.Binary.noHead (head:=true) (v:=[false]) a d j v

end Rule30.QueueVeto.Frontier.Dual
