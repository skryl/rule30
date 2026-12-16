import Rule30.CopperForteContact

/-! The ordinary parse continues during delivery. The phase-five append, both endpoint interventions and common western history remain intact with the new appointment. -/
namespace Rule30.Copper.Forte
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal hiding extra
open Pulse (Word)
open Ruler (frame)
open Track.Latch.Pair (payload)
open GuardFork (Socket)
open Chant (program)
open Track (Lane Sym)
open Track.Mirror (X Y Letter extra)
open Track.Latch.Script (alphabet controller)
open Track.Latch.Silence (front_pick selected_at)
open Track (Triple High)

set_option Elab.async false
set_option maxRecDepth 6200

open Scale (initial)
open Track.Mirror (tape)

theorem moves (x y j : Nat) :
    let q := rig x y
    let u := tape x y
    let c := Chant.reader q u
    let z := Chant.moving q u j
    (∀i w,parse c q.width z i w=true ↔ j=i ∧ w=(iterateSource CTS.next (initial x y) j).tape) ∧
      ∃t,0<t ∧ (∀w,Move c (shape Track.Latch.Script.program) z w ↔ w=t) ∧
        q.time u j+q.period*t=q.time u (j+1) :=
  Chant.simulation (rig x y) (tape x y) j (liveAll x y (j+1))

theorem common (x y : Nat) {t : Nat} (g : t≤(rig x y).tick+1) {i : Int} (f : i≤41) :
    run (row x y) t i=run (row y x) t i := by
  rw [board,board,swapped y x]
  exact Chant.prior (rig x y) (tape x y) (tape y x) g f

theorem reverseWire (x y : Nat) :
    let q := rig x y
    let u := tape x y
    run (Unison.changeBit q u) (q.tick-q.time u q.command) (Chant.port q)= !Scale.bit x y :=
  (Unison.carries (rig x y) (tape x y) (Nat.le_of_lt (joint x y).1.earlier)).trans
    (congrArg Bool.not (joint x y).1.contact)

theorem reversePlate (x y : Nat) :
    Watched.alarm.eventually (Unison.reset (rig x y) (tape x y)) ↔ y<x := by
  rw [Unison.receiver,(joint x y).1.contact,Scale.bit,decide_eq_false_iff_not,Nat.not_le]

theorem invalid (x y i : Nat) (w : Word) :
    let q := rig x y
    let u := tape x y
    let z : Row := fun j => Unison.changeBit q u (j-Chant.base q+↑(q.time u q.command))
    ¬parse (Chant.reader q u) q.width z i (Scale.bit x y::w)=true :=
  Scale.cancel (rig x y) (tape x y) (Scale.bit x y) (joint x y).1 (liveAll x y _) i w


theorem kept (x y : Nat) : (rig x y).command=(Scale.rig x y).command := by
  have f (a b j k : Nat) : (Verse.host a b j).command=(Verse.host a b k).command := rfl
  rw [setup,Scale.setup,socket,Scale.socket]
  exact f _ _ _ _

theorem writes (x y : Nat) :
    let s := iterateSource CTS.next (initial x y) (rig x y).command
    ∃w,s.tape=Scale.bit x y::w ∧ (CTS.next s).tape=
      if Scale.bit x y then w++Track.Latch.Script.program.rules ⟨5,by change 5<8;decide⟩ else w := by
  rw [kept]
  exact Scale.writes _ _

end Rule30.Copper.Forte
