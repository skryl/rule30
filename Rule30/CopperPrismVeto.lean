import Rule30.CopperPrismLimit

/-! Flipping the physically selected bit in a diagnostic copy suppresses every positive report forever, and removes every parse with the old head. Reversing a high pin instead produces a first report. -/
namespace Rule30.Copper.Prism
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age body)
open CTS (Program Config halted)
open Siren (after add Tape Cell plain)
open Plan (Target)
set_option maxRecDepth 4096
open GuardFork (Socket)
open Queue.Tower.Sentry.Canal
open Queue.Binary (parse Move)
open Repetition
variable (p : Target) (w : Word)
open CopperGuard.Two (hitAt)
variable (j : Nat)
local notation "q" => socket p w j
local notation "v" => input w
/-- Diagnostic intervention only. The ordinary receiver is always read on x. -/
def edited (t : Nat) :=
  if t<(q).tick then run (x p w j) t else
    run (Copper.flip (run (x p w j) (q).tick) (q).origin) (t-(q).tick)

theorem intact (t : Nat) (a : t<(q).tick) : edited p w j t=run (x p w j) t := by
  rw [edited,if_pos a]

theorem changed :
    Copper.flip (run (x p w j) (q).tick) (q).origin=
      Copper.place ((q).edit v) (q).station := by
  funext i
  rw [mounted,Socket.start,Copper.flip,Copper.translate,Copper.place,
    Socket.edit,Copper.flip,←(q).place]
  by_cases g : i=(q).origin
  · rw [if_pos g,if_pos (by omega)]
  rw [if_neg g,if_neg (by omega)]

theorem altered (t : Nat) (a : (q).tick≤t) :
    Watched.alarm.fires (edited p w j t) ↔
      hit (run ((q).edit v) (t-(q).tick)) (q).station := by
  rw [edited,if_neg (Nat.not_lt.mpr a),changed]
  exact hitAt ..

theorem kept : Coupler.Panel ((q).edit v) (q).port := by
  apply ((q).panel v).free
  intro i h
  rw [Socket.edit,Copper.flip,if_neg (by omega)]

theorem swap : (q).edit v ((q).port+31)=(!head p w j) := by
  rw [Socket.edit,Copper.flip,if_pos rfl,latch]

theorem veto (h : Mark p w j) (t : Nat) :
    ¬Watched.alarm.fires (edited p w j t) := by
  by_cases a : t<(q).tick
  · rw [intact _ _ _ _ a]
    exact (first p w j h).2 _ (by unfold Socket.due;omega)
  rw [altered _ _ _ _ (by omega)]
  apply ((kept p w j).block ?_).1 _ _
  rw [swap,(low p w j).mpr h];rfl

theorem erased (h : Mark p w j) (k : Nat) (u : Word) :
    ¬parse ((q).sender v) (q).width
      (fun i => edited p w j (q).tick (i-(q).station+↑(q).tick)) k (false::u)=true := by
  simp only [edited,if_neg (Nat.lt_irrefl _),changed,Nat.sub_self,run,Copper.place,
    show ∀ i : Int,(q).station+(i-(q).station+↑(q).tick)=i+↑(q).tick by intro i;omega]
  exact (q).erased (scheduled p w j h) k u

theorem ignite (h : ¬Mark p w j) :
    Watched.alarm.fires (edited p w j (q).due) ∧
      ∀ t<(q).due, ¬Watched.alarm.fires (edited p w j t) := by
  have e : (q).edit v ((q).port+31)=false := by
    rw [swap,Bool.ne_false_iff.mp (mt (low p w j).mp h)];rfl
  have g := ((kept p w j).send e (q).links).1
  constructor
  · rw [altered _ _ _ _ (by unfold Socket.due;omega),Socket.due,Nat.add_sub_cancel_left]
    exact g.1
  intro t l
  by_cases a : t<(q).tick
  · rw [intact _ _ _ _ a]
    exact never _ _ _ h _
  rw [altered _ _ _ _ (by omega)]
  exact g.2 _ (by unfold Socket.due at l;omega)

end Rule30.Copper.Prism
