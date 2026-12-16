import Rule30.CopperScaleContact

/-! Every command keeps the unique moving parse. The generated phase-five head both determines the physical rank and selects the interpreter's long appendant. Separate diagnostic flips test each end of this route. -/
namespace Rule30.Copper.Scale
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

theorem board (x y : Nat) : row x y=Chant.board (rig x y) (tape x y) :=
  installed (tape x y)

theorem common (x y : Nat) {t : Nat} (g : t≤(rig x y).tick+1) {i : Int} (f : i≤41) :
    run (row x y) t i=run (row y x) t i := by
  rw [board,board,swapped y x]
  exact Chant.prior (rig x y) (tape x y) (tape y x) g f

theorem reverseWire (x y : Nat) :
    let q := rig x y
    let u := tape x y
    run (Unison.changeBit q u) (q.tick-q.time u q.command) (Chant.port q)= !bit x y :=
  (Unison.carries (rig x y) (tape x y) (Nat.le_of_lt (reads x y).earlier)).trans
    (congrArg Bool.not (reads x y).contact)

theorem reversePlate (x y : Nat) :
    Watched.alarm.eventually (Unison.reset (rig x y) (tape x y)) ↔ y<x := by
  rw [Unison.receiver,(reads x y).contact,bit,decide_eq_false_iff_not,Nat.not_le]

theorem cancel (q : Socket) (u : Word) (b : Bool) (r : Reads q u b)
    (l : live q.prog u q.command) (i : Nat) (w : Word) :
    let z : Row := fun j => Unison.changeBit q u (j-Chant.base q+↑(q.time u q.command))
    ¬parse (Chant.reader q u) q.width z i (b::w)=true := by
  have g := (Queue.Binary.reaches (c:=Chant.reader q u) rfl l).2.1
  obtain ⟨t,e⟩ := List.head?_eq_some_iff.mp r.head
  rw [e] at g
  exact Unison.rejected q u b t g i w

theorem invalid (x y i : Nat) (w : Word) :
    let q := rig x y
    let u := tape x y
    let z : Row := fun j => Unison.changeBit q u (j-Chant.base q+↑(q.time u q.command))
    ¬parse (Chant.reader q u) q.width z i (bit x y::w)=true :=
  cancel (rig x y) (tape x y) (bit x y) (reads x y) (liveAll x y _) i w

private theorem transfer {p : CTS.Program} (x : CTS.Config p) (v : Bool) (j : Fin p.size)
    (r : x.tape.head?=some v) (g : x.phase.val=j.val) :
    ∃w,x.tape=v::w ∧ (CTS.next x).tape=if v then w++p.rules j else w := by
  obtain ⟨w,l⟩ := List.head?_eq_some_iff.mp r
  refine ⟨w,l,?_⟩
  have u : x.phase=j := Fin.ext g
  rw [CTS.next,l]
  change (if v then w++p.rules x.phase else w)=_
  rw [u]

theorem writes (x y : Nat) :
    let s := iterateSource CTS.next (initial x y) (rig x y).command
    ∃w,s.tape=bit x y::w ∧ (CTS.next s).tape=
      if bit x y then w++Track.Latch.Script.program.rules ⟨5,by change 5<8;decide⟩ else w :=
  transfer (p:=Track.Latch.Script.program) (iterateSource CTS.next (initial x y) (rig x y).command)
    (bit x y) ⟨5,by change 5<8;decide⟩ (reads x y).head (reads x y).phase

end Rule30.Copper.Scale
