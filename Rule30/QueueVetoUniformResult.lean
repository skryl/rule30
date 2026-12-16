import Rule30.QueueVetoUniformLabel

/-! Nonempty labels are recovered injectively, with every selector
and write diagnostic retained at width-only dates. -/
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

variable (w : Word) (b : Bool)

theorem distinct (v : Word) (a : Bool) (h : boot w b=boot v a) : b=a ∧ w=v := by
  have l : w.length=v.length := by
    rcases Nat.lt_trichotomy w.length v.length with u|u|u
    · have q := last v a
      rw [←h,right w b _ (strict u)] at q
      contradiction
    · exact u
    have q := last w b
    rw [h,right v a _ (strict u)] at q
    contradiction
  have q := literal w b
  have r := recover w b
  rw [l,h,literal] at q
  rw [l,h,recover] at r
  exact ⟨Bool.not_inj q.symm,r.symm⟩

def Finish (n : Nat) (y : Nat → Row) (z : Bool) :=
  (z=false → Watched.alarm.fires (y (reportAt n)) ∧
    ∀ t<reportAt n, ¬Watched.alarm.fires (y t)) ∧
  (z=true → ∀ t, ¬Watched.alarm.fires (y t))

private theorem transfer (t : Nat) (j : Int)
    (h : Trace.Finish w b (Trace.edit (start fixed w b) t j) (!bit w b)) :
    Finish w.length (Trace.edit (boot w b) (slot w b+t) j) (!bit w b) := by
  have d (i : Nat) :
      Trace.edit (boot w b) (slot w b+t) j (slot w b+i)=Trace.edit (start fixed w b) t j i := by
    rw [Trace.delayed,if_neg (by omega),matched,Nat.add_sub_cancel_left]
  have z (i : Nat) (l : i<slot w b) :
      ¬Watched.alarm.fires (Trace.edit (boot w b) (slot w b+t) j i) := by
    rw [Trace.delayed,if_pos l]
    exact prior w b i (by rw [(schedule w b).2.1];omega)
  rw [Finish,(schedule w b).2.2.1]
  constructor
  · intro a
    constructor
    · rw [d]
      exact (h.1 a).1
    intro i l
    by_cases f : i<slot w b
    · exact z i f
    rw [show i=slot w b+(i-slot w b) by omega,d]
    exact (h.1 a).2 _ (by omega)
  intro a i
  by_cases f : i<slot w b
  · exact z i f
  rw [show i=slot w b+(i-slot w b) by omega,d]
  exact h.2 a _

theorem selectorVeto :
    Finish w.length (Trace.edit (boot w b) (launch w.length) (selectorAt w.length)) (!bit w b) := by
  rw [(schedule w b).1,alignedSite w b]
  exact transfer w b _ _ (Trace.selector w b)

theorem each (k : Nat) (h : k<w.length) (late : Bool) :
    Finish w.length (Trace.edit (boot w b) (inspect w.length k late) (gateAt w.length k))
      (!bit w b) := by
  rw [inspect,(schedule w b).1,Nat.add_assoc,gateAt,alignedSite w b]
  exact transfer w b _ _ (Trace.each w b k h late)

theorem summary :
    let n := w.length
    let x := encode.row (b::w)
    let c := clock w b
    let t := instant w b (command n)
    c.P=1 ∧ c.E=epoch n ∧
    (x (top n-1) ^^ odd (launch n))= !b ∧ decode n x=w ∧
    (simulation.Rel (first (data w b)) x) ∧
    c.row t (c.tap (rank n))=bit w b ∧
    run x (arrival n) (origin n)=bit w b ∧
    (bit w b=false → Watched.Control.First x (reportAt n)) ∧
    (bit w b=true → ∀ j, ¬Watched.alarm.fires (run x j)) := by
  dsimp only
  rw [installed,List.tail_cons,List.headD_cons]
  refine ⟨rfl,rfl,literal ..,recover ..,Or.inr ⟨_,_,rfl,rfl⟩,(generatedAt ..).2.2,
    ?_,rings w b,quiet w b⟩
  rw [contact,value]

end Rule30.QueueVeto.Frontier.Uniform
