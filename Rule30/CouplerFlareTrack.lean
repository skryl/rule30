import Rule30.CouplerFlareMask

/-! Restart the exact receiver invariant after an arbitrary edit
of the four generated sites. All other cells evolve normally. -/
namespace Rule30.Coupler.FlareMark
open Rotor.Front.Pair.Compass
open Queue
open Queue.Fast (Clock Top)
open Queue.Tower.Sentry.Canal.Refrain (program current marked mark agrees active)
open Queue.Flare
open Center.Reverse (word short)
open Center (word_bit)
open Pulse (Word)
open Ruler (frame)
open Watched.Control.Motion.Vault (Ray.walk)
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option Elab.async false

def repeatCycle : Nat → Nat
  | 0 => bits true
  | i+1 => Rounds.cycle (repeatCycle i)

def walkEdit (f : Fault) : Nat → Nat
  | 0 => Rounds.walk (repeatCycle 15) 5 ^^^ mask f
  | i+1 => Watched.tick (Rounds.edge (5+i)) (walkEdit f i)

variable (n : Nat) (f : Fault)

theorem stable (t : Nat) (i : Int) (h : i+↑t<site n+183) :
    run (trial n f) t i=run (board n true) (170+t) i := by
  rw [run_add]
  apply light_cone
  intro j _ l
  exact same f (by omega) (by omega) (by omega) (by omega)

theorem enter : Armed (run (board n true) 165) (site n) ∧
    Top (run (board n true) 165) (site n) (repeatCycle 15) := by
  have v : Rounds.waits (fun y => y==repeatCycle 15) 15 (bits true)=true := by decide +kernel
  obtain ⟨z,p,g,b,_⟩ := Rounds.through (ready n true) (top n true) v
  rw [beq_iff_eq] at p
  rw [p] at b
  exact ⟨g,b⟩

theorem progress (t : Nat) (h : t≤6) :
    Top (run (trial n f) t) (site n) (walkEdit f t) := by
  induction t with
  | zero =>
    have w := Rounds.path (enter n).1 (enter n).2 (show 5≤11 by decide)
    rw [←run_add] at w
    intro i
    rw [run,trial,change,walkEdit,Nat.testBit_xor,show site n+↑i-site n=↑i by omega,
       show (i:Int).toNat=i by omega,w]
  | succ t ih =>
    rw [run,walkEdit]
    refine Rounds.step ?_ (ih (by omega))
    intro i l
    rw [stable n f t i (by omega)]
    have a := ((enter n).1.prefix (5+t) (by omega)).1 i l
    rw [←run_add,show 165+(5+t)=170+t by omega] at a
    exact a

theorem back : Armed (restart n f) (site n) := by
  have q : Armed (run (board n true) 176) (site n) :=
    (samples n 16 (by decide)).1.ready.armed
  constructor
  · intro i l
    rw [restart,stable _ _ _ _ (by omega)]
    exact q.1 i l
  have m (i : Nat) (a : Int) (l : a+↑i≤site n+4) :
      word (restart n f) a i=word (run (board n true) 176) a i := by
    induction i generalizing a with
    | zero => rw [word,word]
    | succ i ih =>
      rw [word,word,ih _ (by omega),restart,stable _ _ _ _ (by omega)]
  rw [m _ _ (by omega)]
  exact q.2

end Rule30.Coupler.FlareMark
