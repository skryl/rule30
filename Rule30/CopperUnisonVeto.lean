import Rule30.CopperUnisonWire

/-! Diagnostic only. Flipping the genuine launch rank excludes every parse of its original head and reverses the later contact bit. Damage en route need not spare the prepared receiver. -/
namespace Rule30.Copper.Unison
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
open Chant (program seedTape)
open Track (Triple High)
open Track.Latch (Emitter)
set_option Elab.async false
set_option maxRecDepth 4096

def changeBit (q : Socket) (v : Word) :=
  Copper.flip (run (Chant.board q v) (q.time v q.command)) (Chant.atSite q v q.command)

theorem single (x : Row) (j : Int) : Rightmost (Copper.flip x j) x j := by
  constructor
  · rw [Copper.flip,if_pos rfl]
    cases x j <;> decide
  intro i l
  rw [Copper.flip,if_neg (by omega)]

theorem transport (x : Row) (u v : Nat) (r R : Int)
    (h : u≤v) (a : r+↑(v-u:Nat)=R) :
    run (Copper.flip (run x u) r) (v-u) R=(!run x v R) := by
  have l := ((single (run x u) r).after (v-u)).1
  rw [←run_add,Nat.add_sub_of_le h,a] at l
  exact Bool.eq_not_of_ne l

theorem carries (q : Socket) (v : Word) (a : q.time v q.command≤q.tick) :
    run (changeBit q v) (q.tick-q.time v q.command) (Chant.port q) =
      (!run (Chant.board q v) q.tick (Chant.port q)) := by
  unfold changeBit
  apply transport _ _ _ _ _ a
  rw [atLaunch,←atPort];unfold ray;omega

theorem rejected (q : Socket) (v : Word) (b : Bool) (u : Word)
    (h : age 0 v+q.strobe v q.command=age q.command (b::u)) (i : Nat) (w : Word) :
    let u' : Row := fun j => changeBit q v (j-Chant.base q+↑(q.time v q.command))
    ¬parse (Chant.reader q v) q.width u' i (b::w)=true := by
  have d : (Chant.reader q v).E+q.strobe v q.command=age q.command (b::u) := h
  refine Queue.Binary.noHead d ?_ i w
  have e (j : Int) :
      (Chant.reader q v).row (q.strobe v q.command) j=
        run (Chant.board q v) (q.time v q.command) (j-Chant.base q+↑(q.time v q.command)) :=
    (Chant.physical q v _ j).symm
  constructor
  · dsimp only
    rw [changeBit,e,Copper.flip,Chant.atSite,if_pos rfl]
    exact fun a => (Bool.not_eq_self _).mp a
  intro j l
  dsimp only
  rw [changeBit,e,Copper.flip,if_neg (by unfold Chant.atSite;omega)]

variable (P : Word) (n : Nat)

theorem critical (b : Bool) :
    let q := rig P n
    run (changeBit q (tape b)) (q.tick-q.time (tape b) (K n)) (Chant.port q)=(!b) :=
  (carries (rig P n) (tape b) (inside P n b).1).trans (congrArg Bool.not (contact P n b))

theorem invalid (b : Bool) (i : Nat) (w : Word) :
    let q := rig P n
    let u' : Row := fun j => changeBit q (tape b) (j-Chant.base q+↑(q.time (tape b) (K n)))
    ¬parse (Chant.reader q (tape b)) q.width u' i (b::w)=true := by
  have h : age 0 (tape b)+(rig P n).strobe (tape b) (K n)=
      age (K n) (if b then true::List.replicate 9 false else low) := by
    rw [rig,strobe,initial]
  cases b
  · exact rejected (rig P n) (tape false) false low.tail h i w
  exact rejected (rig P n) (tape true) true (List.replicate 9 false) h i w

end Rule30.Copper.Unison
