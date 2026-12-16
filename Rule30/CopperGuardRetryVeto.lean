import Rule30.CopperGuardRetryAlarm

/-!
Causal test. All earlier trains are intact in the diagnostic copy.
Overriding only the one later head removes the all-time report.
That edit also invalidates every parse with the old head.
-/
namespace Rule30.Copper.GuardRetry
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)

open GuardFork (Socket)
open CopperGuard.Two (hitAt)
open Watched (alarm)
open Queue.Tower.Sentry.Canal (hit)
open Queue.Binary (parse)

def edit (n : Nat) (b : Bool) :=
  Copper.flip (run (seed n (input b)) (socket n).tick) ((socket n).port+31)
def edited (n : Nat) (b : Bool) (t : Nat) :=
  let x := initialRow n b
  let q := socket n
  if t<q.tick then run x t else run (Copper.flip (run x q.tick) q.origin) (t-q.tick)

variable (n : Nat) (b : Bool)

theorem flipped : edit n b ((socket n).port+31)=(!b) := by
  rw [edit,Copper.flip,if_pos rfl,latch]

theorem preserved : Coupler.Panel (edit n b) (socket n).port := by
  have p : Coupler.Panel _ _ := fit n (input b)
  apply p.free
  intro i h
  rw [edit,Copper.flip,if_neg (by omega)]

theorem changed :
    Copper.flip (run (initialRow n b) (socket n).tick) (socket n).origin=
      Copper.place (edit n b) (socket n).station := by
  funext i
  rw [installed,startRow,Copper.flip,Copper.translate,Copper.place,edit,Copper.flip,←(socket n).place]
  by_cases g : i=(socket n).origin
  · rw [if_pos g,if_pos (by omega)]
  rw [if_neg g,if_neg (by omega)]

theorem intact (t : Nat) (a : t<(socket n).tick) :
    edited n b t=run (initialRow n b) t := by simp only [edited,if_pos a]

theorem altered (t : Nat) (a : (socket n).tick≤t) :
    alarm.fires (edited n b t) ↔ hit (run (edit n b) (t-(socket n).tick)) (socket n).station := by
  simp only [edited,if_neg (Nat.not_lt.mpr a),changed]
  exact hitAt ..

theorem veto (t : Nat) : ¬alarm.fires (edited n false t) := by
  by_cases a : t<(socket n).tick
  · rw [intact _ _ _ a]
    exact silent _ _ _ (by unfold Socket.due;omega)
  rw [altered _ _ _ (by omega)]
  exact ((preserved n false).block (flipped n false)).1 _ _

theorem ignite :
    alarm.fires (edited n true (socket n).due) ∧
      ∀ t<(socket n).due, ¬alarm.fires (edited n true t) := by
  have g := ((preserved n true).send (flipped n true) (socket n).links).1
  constructor
  · rw [altered _ _ _ (by unfold Socket.due;omega),Socket.due,Nat.add_sub_cancel_left]
    exact g.1
  intro t l
  by_cases a : t<(socket n).tick
  · rw [intact _ _ _ a]
    exact never _ _
  rw [altered _ _ _ (by omega)]
  exact g.2 _ (by unfold Socket.due at l;omega)

theorem erased (k : Nat) (w : Word) :
    ¬parse (board n false) (socket n).width
      (fun i => edited n false (socket n).tick (i-(socket n).station+↑(socket n).tick))
      k (false::w)=true := by
  have e : (board n false).E+(socket n).elapsed=
      age (count n) (false::true::true::false::payload n) := lateAge n
  apply Queue.Binary.noHead e
  have g : (board n false).tap (count n+1)=(socket n).ray := tap _ _ _ (Nat.le_refl _)
  rw [g]
  have h := (socket n).position
  simp only [edited,if_neg (Nat.lt_irrefl _),changed,Nat.sub_self,run,Copper.place,
    show ∀ i : Int,(socket n).station+(i-(socket n).station+↑(socket n).tick)=i+↑(socket n).tick
      by intro i;omega]
  constructor
  · dsimp only
    rw [h,flipped,value];decide
  intro i l
  dsimp only
  rw [edit,Copper.flip,if_neg (by omega)]
  rfl

end Rule30.Copper.GuardRetry
