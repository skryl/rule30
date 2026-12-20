import Rule30.LampStopShuttleSwitchPair

/-! A changed row and a valid row need agree only through the observable
protocol. Unread packets, the phase register and the complete alarm train
are handled without assumptions on unrelated cells farther east. -/
namespace Rule30.LampStop.Shuttle.Switch
open Packet TritLatch
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 2600000

structure SameLog (y z : Nat → Row) (l : Nat) (u : Commands) : Prop where
  tape : cards y (16*l+u.length) l=cards z (16*l+u.length) l
  phase : y (3456*l) (origin u.length+8)=z (3456*l) (origin u.length+8)
  alarm : ∀ t,pulse.fires (y t) ↔ pulse.fires (z t)

variable {x r : Row} {u : Commands} {p b : Bool} {a w : Word}
variable {l : Nat} {y z : Nat → Row}

theorem Inverts.positive (h : Inverts u) : 1≤u.length := by
  cases u with
  | nil => exact False.elim ((by decide : trit.execute (stateBit true) []≠stateBit (!true)) (h true))
  | cons x u => rw [List.length_cons];omega

theorem SameLog.equal (h : SameLog y z l u) :
    display y (16*l+u.length) l=display z (16*l+u.length) l := by
  rw [display,display,Nat.add_sub_cancel_left,h.tape,h.phase]

theorem SameLog.next (h : SameLog (shift y 3456) (shift z 3456) l u)
    (a : pair y (16+(16*l+u.length))=pair z (16+(16*l+u.length)))
    (g : ∀t,t<3456 → ¬pulse.fires (y t)) (f : ∀t,t<3456 → ¬pulse.fires (z t)) :
    SameLog y z (l+1) u := by
  constructor
  · rw [cards,cards,show 16*(l+1)+u.length=16+(16*l+u.length) by omega,
      Nat.add_sub_cancel_left,a,h.tape]
  · rw [show 3456*(l+1)=3456+3456*l by omega]
    exact h.phase
  intro t
  by_cases q : t<3456
  · exact iff_of_false (g t q) (f t q)
  have e := h.alarm (t-3456)
  rw [shift,shift,Nat.add_sub_of_le (by omega)] at e
  exact e

theorem cons (b : Bool) (w : Word) (u : Commands) :
    queue (b::w) u=entry b++queue w u := by
  rw [queue,List.flatMap_cons,List.append_assoc,queue]

theorem Live.pair (h : Live x (stateBit p) (queue (b::w) u)) :
    Switch.pair (run x) (16+(16*w.length+u.length))=give p b := by
  rw [cons] at h
  rw [←size]
  exact h.showPair

theorem Live.silent (h : Live x (stateBit p) (queue (b::w) u)) (t : Nat) (a : t<3456) :
    ¬pulse.fires (run x t) := h.quiet _ (by rw [size,List.length_cons];omega)

theorem Live.shared (h : Live x (stateBit p) (queue w u)) (g : Live r (stateBit p) (queue w u))
    (i : Inverts u) : SameLog (run x) (run r) w.length u := by
  induction w generalizing p x r with
  | nil =>
    constructor
    · rfl
    · have a := h.reg 8 (by decide)
      have b := g.reg 8 (by decide)
      rw [size,List.length_nil,show 16*0+u.length=u.length by omega] at a b
      exact a.symm.trans b
    intro t
    rw [report h i,report g i]
  | cons b w ih =>
    rw [List.length_cons]
    apply SameLog.next _ (h.pair.trans g.pair.symm) h.silent g.silent
    rw [stepShift,stepShift]
    exact ih h.normal g.normal

theorem Live.replaced (h : Live x (stateBit p) (queue (b::w) u))
    (g : Live r (stateBit p) (queue ((!b)::w) u)) (i : Inverts u) :
    SameLog (revise x p b (queue w u).length) (run r) (w.length+1) u := by
  rw [cons] at h
  have l : 1≤(queue w u).length := by have := i.positive;rw [size];omega
  have a := h.output l
  rw [size] at a
  apply SameLog.next _ _ (h.silence l) g.silent
  · have e := (h.continueOn l).shared g.normal i
    have q := lastLength p b
    rw [stepShift,revise,patchAfter _ _ _ _ (by unfold wait;omega)]
    exact e
  rw [size,a,g.pair]

end Rule30.LampStop.Shuttle.Switch
